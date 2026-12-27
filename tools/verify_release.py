"""Pin release evidence and record successful Lean checks at an explicit commit."""

import argparse
from bisect import bisect_left
from collections import defaultdict
from contextlib import contextmanager
from datetime import date
import fcntl
from functools import cached_property
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shlex
import signal
import subprocess
import tempfile
import tomllib

import yaml

from .catalogue import ROOT, validate
from .publication import passed_targets
from .release_audit_cache import AXIOMS as ALLOWED_AXIOMS
from .release_audit_cache import AuditCache, ProofInputs, REVISION, git_blobs, verification_checks

LEAN_REFERENCE = "P000500"
IDENTIFIER = re.compile(r"[^\W\d][\w'₀-₉]*(?:\.[^\W\d][\w'₀-₉]*)*", re.UNICODE)
RECORD_ID = re.compile(r"[A-Z]+\d{6,}")
AXIOMS = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
QUANTITIES = {
    ("MOD000001", "MEAS000001"): (
        "bilinearRank", "`bilinearRank` is the least length of a rank-one decomposition of the map's structure tensor."
    ),
    ("MOD000002", "MEAS000002"): (
        "borderRank", "`borderRank` is the least rank whose Zariski closure contains the tensor."
    ),
    ("MOD000009", "MEAS000006"): (
        "totalComplexity", "`totalComplexity` minimizes the total number of scalar arithmetic operations."
    ),
    ("MOD000011", "MEAS000006"): (
        "totalComplexity", "`totalComplexity` minimizes the operation count with negations counted."
    ),
    ("MOD000012", "MEAS000003"): (
        "quadraticComplexity", "`quadraticComplexity` minimizes the products of two linear forms."
    ),
}
COSTS = {
    "MEAS000001": "bilinear products",
    "MEAS000003": "products",
    "MEAS000004": "addition gates",
    "MEAS000005": "products and addition gates",
    "MEAS000006": "total arithmetic operations",
    "MEAS000007": "operations including divisions",
    "MEAS000008": "nonscalar operations",
}


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args])


class Commit:
    def __init__(self, root, ref):
        self.root = root
        self.revision = git(root, "rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()
        self.algorithm = git(root, "rev-parse", "--show-object-format").decode().strip()
        self.blobs = {}
        for entry in git(root, "ls-tree", "-rz", self.revision).split(b"\0"):
            if entry:
                metadata, name = entry.split(b"\t", 1)
                mode, kind, oid = metadata.decode().split()
                if kind == "blob" and mode in {"100644", "100755"}:
                    self.blobs[os.fsdecode(name)] = oid

    def unchanged(self, name):
        path = PurePosixPath(name)
        if path.is_absolute() or ".." in path.parts or name not in self.blobs:
            return False
        local = self.root / path
        if local.is_symlink() or not local.resolve().is_relative_to(self.root):
            return False
        try:
            data = local.read_bytes()
        except OSError:
            return False
        blob = hashlib.new(self.algorithm, f"blob {len(data)}\0".encode() + data)
        return blob.hexdigest() == self.blobs[name]

    def routine_unchanged(self, source):
        folder, dependencies = self.routine_files(source)
        if not dependencies:
            return False
        local = {p.relative_to(self.root).as_posix() for p in (self.root / folder).rglob("*")
                 if p.is_file()}
        return {name for name in dependencies if name.startswith(folder)} == local and all(
            self.unchanged(name) for name in dependencies
        )

    @cached_property
    def sorted_paths(self):
        return sorted(self.blobs)

    def routine_files(self, source):
        name = source["path"]
        manifest = source.get("manifest", str(PurePosixPath(name).parent / "implementation.yml"))
        folder = PurePosixPath(manifest).parent.as_posix() + "/"
        if name not in self.blobs or manifest not in self.blobs:
            return folder, {}
        first = bisect_left(self.sorted_paths, folder)
        last = bisect_left(self.sorted_paths, folder[:-1] + "0")
        files = self.sorted_paths[first:last]
        return folder, {path: self.blobs[path] for path in [name, *files]}


def journal_names(folder):
    blocked_ids, paths = set(), set()
    for path in folder.glob("*.json") if folder else ():
        try:
            journal = json.loads(path.read_text())
        except FileNotFoundError:
            continue
        if journal.get("status") != "open":
            continue
        blocked_ids.update(RECORD_ID.findall(journal.get("label", "")))
        for entry in (journal, *journal.get("operations", [])):
            blocked_ids.update(entry.get("ids", []))
            blocked_ids.update(entry.get("block", []))
            if entry.get("path"):
                paths.add(Path(entry["path"]).resolve())
    return blocked_ids, paths


def blocked(journals, key, path):
    ids, paths = journals
    return key in ids or path in paths or any(parent in paths for parent in path.parents)


def write_atomic(path, old, updated):
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent, delete=False) as file:
        file.write(updated)
        temporary = Path(file.name)
    try:
        if old is None:
            # A competing allocator cannot overwrite or claim this name.
            temporary.chmod(0o644)
            os.link(temporary, path)
        else:
            if path.read_text(encoding="utf-8") != old:
                raise ValueError(f"changed during release check: {path}")
            temporary.chmod(path.stat().st_mode & 0o777)
            temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)


def citations(record):
    """Return the locations of local formalization citations, including definition citations."""
    def visit(item, route=()):
        if isinstance(item, list):
            for index, value in enumerate(item):
                yield from visit(value, (*route, index))
        elif isinstance(item, dict):
            if item.get("reference") == LEAN_REFERENCE and str(item.get("path", "")).endswith(".lean"):
                yield route, item
            for key, value in item.items():
                if key != "source" or "method" not in item:
                    yield from visit(value, (*route, key))

    yield from visit(record)


def declaration_citations(citation):
    if "declaration" in citation:
        yield citation
    else:
        for entry in citation.get("declarations", []):
            yield dict(citation, declaration=entry["name"], path=entry.get("path", citation["path"]))


def edit_revisions(raw, updates):
    """Replace revision scalars in place, preserving comments and record formatting."""
    root = yaml.compose(raw)
    edits = []
    for route, revision in updates:
        node = root
        for key in route:
            if isinstance(key, int):
                node = node.value[key]
            else:
                node = next(value for name, value in node.value if name.value == key)
        existing = next((value for key, value in node.value if key.value == "revision"), None)
        if existing:
            edits.append((existing.start_mark.index, existing.end_mark.index, revision))
        elif node.flow_style:
            position = node.end_mark.index - 1
            edits.append((position, position, f", revision: {revision}"))
        else:
            mark = node.start_mark
            edits.append((mark.index, mark.index, f"revision: {revision}\n" + " " * mark.column))
    for start, end, text in sorted(edits, reverse=True):
        raw = raw[:start] + text + raw[end:]
    return raw


def records(root):
    for pattern in ("*/*.yml", "*/*/*.yml"):
        for file in sorted(root.glob(pattern)):
            try:
                raw = file.read_text(encoding="utf-8")
            except FileNotFoundError:
                continue
            data = yaml.safe_load(raw)
            if isinstance(data, dict) and isinstance(data.get("id"), str):
                yield file, raw, data


def command(args, cwd, env=None, timeout=3600):
    with subprocess.Popen(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, start_new_session=True) as job:
        try:
            output, _ = job.communicate(timeout=timeout)
        except (subprocess.TimeoutExpired, KeyboardInterrupt):
            try:
                os.killpg(job.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            job.communicate()
            raise
        return job.returncode, output


@contextmanager
def lean_worktree(commit, parent, reused_cache=None):
    cache = commit.root / ".lake"
    with tempfile.TemporaryDirectory(dir=parent, prefix="verify-release-") as tmp:
        checkout = Path(tmp) / "proofs"
        git(commit.root, "worktree", "add", "--detach", str(checkout), commit.revision)
        try:
            for name in ("lean-toolchain", "lake-manifest.json"):
                if (checkout / name).read_bytes() != (commit.root / name).read_bytes():
                    raise ValueError(f"{name} differs from the source of the offline build cache")
            copied = checkout / ".lake"
            if reused_cache:
                if (reused_cache.parent != Path(parent).resolve()
                        or reused_cache == cache.resolve()
                        or (reused_cache / ".release-commit").read_text().strip() != commit.revision):
                    raise ValueError("The reused cache must be a saved disposable cache for the selected commit")
                reused_cache.rename(copied)
            else:
                copied.mkdir()
                packages = copied / "packages"
                packages.mkdir()
                cache_entries = [(cache / "build", copied / "build")]
                cache_entries += [(package, packages / package.name) for package in (cache / "packages").iterdir()]
                for entry, destination in cache_entries:
                    source = entry.resolve(strict=True)
                    for path in source.rglob("*"):
                        if path.is_symlink() and (os.path.isabs(os.readlink(path))
                                                   or not path.resolve().is_relative_to(source)):
                            raise ValueError(f"build cache link escapes the copy: {path}")
                    subprocess.run(["cp", "-a", "--reflink=auto", "--", str(source), str(destination)], check=True)
            try:
                yield checkout
            except BaseException:
                if reused_cache:
                    copied.rename(reused_cache)
                raise
        finally:
            git(commit.root, "worktree", "remove", "--force", str(checkout))


def module_name(path, roots):
    path = PurePosixPath(path)
    for root in roots:
        if path.is_relative_to(root):
            module = ".".join(path.relative_to(root).with_suffix("").parts)
            if IDENTIFIER.fullmatch(module):
                return module
    raise ValueError(f"no build target for {path}")


def audit_source(requests):
    lines = [f"import {module}" for module in sorted(set(requests.values()))]
    lines += ["set_option pp.universes true", "set_option pp.fullNames true"]
    positions = {}
    for declaration in requests:
        lines.append(f"#print sig {declaration}")
        positions[len(lines)] = (declaration, "statement")
        lines.append(f"#print axioms {declaration}")
        positions[len(lines)] = (declaration, "axioms")
    return "\n".join(lines) + "\n", positions


def parse_audit(output, positions):
    checks = {}
    for line in output.splitlines():
        try:
            message = json.loads(line)
        except json.JSONDecodeError:
            continue
        if not isinstance(message, dict) or message.get("severity") != "information":
            continue
        position = message.get("pos", {}).get("line")
        if position not in positions:
            continue
        declaration, kind = positions[position]
        value = message["data"].strip()
        if kind == "axioms":
            match = AXIOMS.fullmatch(value)
            if not match or match[1] != declaration:
                continue
            rendered = (a.strip() for a in (match[2] or "").split(","))
            value = sorted(re.sub(r"\.\{[^{}]*\}$", "", axiom) for axiom in rendered if axiom)
        if kind == "statement" and not re.search(r"\b" + re.escape(declaration) + r"(?=[\s.:])", value):
            continue
        checks.setdefault(declaration, {})[kind] = value
    passed = {name: check for name, check in checks.items() if check.get("statement")
              and "axioms" in check and set(check["axioms"]) <= ALLOWED_AXIOMS}
    return passed


def audit(checkout, wrapper, requests, env, timeout, built=False, checkpoint=None):
    """Build in batches and isolate failed builds or audits without repeating successful builds."""
    if not requests:
        return {}
    prefix = [str(wrapper), "--lake", f"--dir={checkout}", "--rehash"]
    entries = list(requests.items())
    try:
        if not built:
            status, output = command(prefix + ["build", *sorted(set(requests.values()))], checkout, env, timeout)
            built = status == 0
        if built and len(entries) > 32:
            passed = {}
            for group in batches(entries, 32):
                passed.update(audit(checkout, wrapper, dict(group), env, timeout, built=True, checkpoint=checkpoint))
            return passed
        if built:
            source, positions = audit_source(requests)
            with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", suffix=".lean",
                                             dir=checkout) as file:
                file.write(source)
                file.flush()
                status, output = command(prefix + ["env", "lean", "--json", "-DwarningAsError=true",
                                                  file.name], checkout, env, timeout)
            if status == 0:
                passed = parse_audit(output, positions)
                for name in sorted(requests.keys() - passed.keys()):
                    print(f"Audit omitted {name}: missing signature or disallowed axioms")
                if checkpoint:
                    checkpoint(passed)
                return passed
    except subprocess.TimeoutExpired:
        output = f"timed out after {timeout} seconds"
    if len(entries) == 1:
        print(f"Check failed for {entries[0][0]}: {output[-2000:].strip()}")
        return {}
    middle = len(entries) // 2
    return (audit(checkout, wrapper, dict(entries[:middle]), env, timeout, built, checkpoint)
            | audit(checkout, wrapper, dict(entries[middle:]), env, timeout, built, checkpoint))


def scope(record, citation, statement, by_id, previous):
    key = record["id"]
    if key.startswith("C") and citation["declaration"] == f"Circuits.{key}.correct":
        return {"coverage": "partial",
                "statement": f"Circuit {key} computes its map under the hypotheses of the declaration.",
                "correspondence": "The correctness theorem identifies the outputs of the circuit with the map.",
                "limitations": "The theorem establishes correctness. It leaves arithmetic costs to the circuit file."}
    if not key.startswith("R"):
        return None
    model, measure = (record[k]["id"] for k in ("model", "measure"))
    witness = re.fullmatch(r"Circuits\.(C\d+)\.correct", citation["declaration"])
    if witness:
        circuit = by_id.get(witness[1], {})
        algorithm = by_id.get(circuit.get("algorithm"), {})
        cost = any(x["model"] == record["model"] and x["measure"] == record["measure"]
                   and x["value"] == record.get("value") and x["relation"] in {"exact", "upper-bound", "attainable-point"}
                   for x in circuit.get("costs", []))
        same_instance = {**algorithm.get("parameters", {}), **circuit.get("parameters", {})} == record.get("parameters", {})
        restrictions = {json.dumps(a, sort_keys=True) for entry in (algorithm, circuit)
                        for a in entry.get("assumptions", [])}
        stated = {json.dumps(a, sort_keys=True) for a in record.get("assumptions", [])}
        full_domain = (not circuit.get("input_domain") and not algorithm.get("input_domain")
                       and not circuit.get("nonvanishing") and not algorithm.get("nonvanishing")
                       and (circuit.get("domain") or algorithm.get("domain")) in (None, record.get("domain"))
                       and restrictions <= stated)
        declaration = by_id.get(record["map"], {}).get("formalization", {}).get("declarations", [])
        matches_map = declaration and re.search(r"\b" + re.escape(declaration[0]["name"]) + r"\b", statement)
        if (record["relation"] in {"upper-bound", "attainable-point"} and cost and same_instance
                and full_domain and matches_map and not record.get("constraints")
                and algorithm.get("map") == record["map"] and measure in COSTS
                and circuit["algorithm"] in record.get("algorithms", [])):
            return {"coverage": "full", "statement": record["statement"],
                    "correspondence": f"The theorem proves correctness of {witness[1]}, and the circuit cost under "
                    f"{model} counts the {COSTS[measure]} stated in the claim."}
    else:
        expected = QUANTITIES.get((model, measure))
        if (model, measure, record["relation"]) == ("MOD000012", "MEAS000003", "lower-bound"):
            expected = ("multiplicativeComplexity", "`multiplicativeComplexity` minimizes the number of nonscalar products.")
        mapping = by_id.get(record["map"], {}).get("formalization", {})
        declarations = [d["name"] for d in mapping.get("declarations", [])]
        if expected and re.search(r"\b" + expected[0] + r"\b", statement) and any(
                re.search(r"\b" + re.escape(name) + r"\b", statement) for name in declarations):
            matched = previous.get((key, citation["path"], citation["declaration"], " ".join(statement.split())))
            if matched and matched["statement"] == record["statement"]:
                return {"coverage": "full", "statement": record["statement"],
                        "correspondence": (matched["correspondence"]
                                           if matched["correspondence"].startswith(expected[1])
                                           else expected[1] + " " + matched["correspondence"])}
            return {"coverage": "partial", "statement": record["statement"],
                    "correspondence": expected[1],
                    "limitations": "The claimed value, direction, and hypotheses require a correspondence review."}
    return {"coverage": "partial", "statement": record["statement"],
            "correspondence": "The cited declaration was checked against the allowed axioms.",
            "limitations": "The correspondence between the declaration and the full catalogue claim requires review."}



def existing_correspondences(records):
    verified = {}
    for record in records:
        if (record.get("method") != "proof-assistant" or record.get("source", {}).get("reference") != LEAN_REFERENCE
                or record.get("lifecycle", {}).get("status", "active") != "active"):
            continue
        for target in record.get("targets", []):
            scope = target["scope"]
            key = target.get("result")
            if not key or scope["coverage"] != "full":
                continue
            outcomes = [run["outcomes"][key] for run in record.get("runs", []) if key in run.get("outcomes", {})]
            if outcomes and outcomes[-1]["outcome"] == "passed":
                verified[(key, target.get("path"), target["declaration"],
                          " ".join(target["formal_statement"].split()))] = scope
    return verified



def preserve_verified_pins(record, updates, verified, observed, by_id, previous):
    """Keep a previously verified release citation until its replacement covers the claim."""
    located = dict(citations(record))
    eligible = []
    for route, revision in updates:
        citation = located.get(route, {})
        identity = tuple(citation.get(field) for field in ("reference", "revision", "path", "declaration"))
        if (record["id"], identity) in verified:
            audit_result = observed.get(citation.get("declaration"), {})
            new_scope = (scope(record, citation, audit_result["statement"], by_id, previous)
                         if "statement" in audit_result else None)
            if not new_scope or new_scope["coverage"] != "full":
                continue
        eligible.append((route, revision))
    return eligible, len(updates) - len(eligible)



def verification(key, revision, version, entries):
    targets, outcomes = zip(*entries)
    result = {
        "id": key, "name": "Lean verification of catalogue claims", "method": "proof-assistant",
        "source": {"reference": LEAN_REFERENCE, "revision": revision},
        "checker": {"name": "Lean", "version": version},
        "formalization": {"axiom_audit": {"allowed_axioms": sorted(ALLOWED_AXIOMS)}},
        "replay": {
            "commands": [shlex.join(["python3", "-m", "tools.verify_release", "--lean-commit", revision,
                                      "--check-only", "--recheck", *[part for target in targets for kind in ("result", "circuit", "algorithm", "implementation")
                                                        if kind in target for part in ("--target", target[kind])]])],
            "success": "Every cited declaration builds and uses only the allowed axioms.",
        },
    }
    if len(entries) == 1:
        target = dict(targets[0])
        result["scope"] = target.pop("scope")
        result["source"]["path"] = target.pop("path")
        result["source"]["declaration"] = target.pop("declaration")
        result["formalization"]["statement"] = target.pop("formal_statement")
        result["target"] = target
        result["runs"] = [{"date": date.today().isoformat(), "origin": "opentanuki", **outcomes[0]}]
    else:
        result["targets"] = list(targets)
        result["runs"] = [{"date": date.today().isoformat(), "origin": "opentanuki",
                           "outcomes": {next(iter(target.values())): outcome
                                        for target, outcome in entries}}]
    return result


def allocate_verification(directory, revision, version, entries):
    # Lock the directory inode to avoid leaving a lock artifact in the catalogue.
    fd = os.open(directory, os.O_RDONLY | os.O_DIRECTORY)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        number = max((int(path.stem[1:]) for path in directory.glob("V*.yml")
                      if re.fullmatch(r"V\d+", path.stem)), default=0) + 1
        key = f"V{number:06d}"
        record = verification(key, revision, version, entries)
        validate("verification", record)
        write_atomic(directory / f"{key}.yml", None, yaml.safe_dump(record, sort_keys=False, allow_unicode=True))
        return key
    finally:
        os.close(fd)


def batches(items, size):
    for start in range(0, len(items), size):
        yield items[start:start + size]


def target_contents(scope, receipt):
    """Compare identical declared coverage and Lean evidence independently of the run notes."""
    return json.dumps([scope, receipt["statement"], sorted(receipt["axioms"])], sort_keys=True)


def unchanged_audited_pin(record, citation, observed, recorded, by_id, previous):
    revision = citation.get("revision")
    declarations = list(declaration_citations(citation))
    if not revision or not declarations:
        return False
    for proof in declarations:
        name = proof["declaration"]
        receipt = observed.get(name, {})
        if revision not in receipt.get("equivalent_revisions", ()):
            return False
        if "statement" not in receipt:
            continue
        coverage = scope(record, proof, receipt["statement"], by_id, previous)
        if coverage and target_contents(coverage, receipt) not in recorded[revision, record["id"], proof["path"], name]:
            return False
    return True


def matching_inputs(commit, revision, requests, fingerprints, context):
    if revision == commit.revision:
        return {name for _, name in requests if fingerprints.get(name)}
    try:
        previous = Commit(commit.root, revision)
    except subprocess.CalledProcessError:
        return set()
    with git_blobs(commit.root) as read:
        try:
            inputs = ProofInputs(previous.revision, previous.blobs, read)
        except (KeyError, ValueError):
            return set()
        if not inputs.pinned or inputs.context != context:
            return set()
        return {name for path, name in requests
                if fingerprints.get(name) and inputs.fingerprint(path) == fingerprints[name]}


def saved_receipts(records, cache, commit, paths, fingerprints, context, version):
    found = cache.find(fingerprints)
    older = defaultdict(list)
    for record in records:
        if record.get("checker", {}).get("version") != version:
            continue
        for revision, _, path, name, _, receipt in verification_checks(record):
            if name in found or paths.get(name) != path or not fingerprints.get(name):
                continue
            older[revision].append((path, name, receipt))

    for revision in [commit.revision, *sorted(set(older) - {commit.revision})]:
        candidates = [(path, name, receipt) for path, name, receipt in older[revision] if name not in found]
        if not candidates:
            continue
        compatible = matching_inputs(commit, revision, {(path, name) for path, name, _ in candidates},
                                     fingerprints, context)
        matched = [(fingerprints[name], name, receipt) for _, name, receipt in candidates if name in compatible]
        cache.remember(matched)
        found.update((name, receipt) for _, name, receipt in matched)
    return found


def check_pinned_packages(checkout, packages=None):
    manifest = json.loads((checkout / "lake-manifest.json").read_text())
    packages = packages or checkout / manifest["packagesDir"]
    for package in manifest["packages"]:
        if package["type"] != "git":
            continue
        directory = packages / package["name"]
        revision = git(directory, "rev-parse", "HEAD").decode().strip()
        if revision != package["rev"]:
            raise ValueError(f"The copied package {package['name']} does not match its pinned revision")
        status = subprocess.check_output(["git", "--no-optional-locks", "-C", str(directory),
                                          "status", "--porcelain", "--untracked-files=no"])
        untracked_sources = git(directory, "ls-files", "--others", "--exclude-standard", "--", "*.lean")
        if status or untracked_sources:
            raise ValueError(f"The copied package {package['name']} contains unpinned source changes")



def verify_declarations(args, commit, wrapper, pending, by_id, failed):
    if not pending:
        return {}, ""
    existing_pins = defaultdict(set)
    required_statements = set()
    with git_blobs(commit.root) as read:
        config = tomllib.loads(read(commit.blobs["lakefile.toml"]).decode())
        toolchain = read(commit.blobs["lean-toolchain"]).decode().strip().split(":")[-1]
        version = toolchain.removeprefix("v")
        roots = [PurePosixPath(lib.get("srcDir", ".")) for lib in config["lean_lib"]]
        declarations = {}
        paths = {}
        conflicting = set()
        for key, (_, _, _, proofs) in pending.items():
            for citation in proofs:
                name, path = citation["declaration"], citation["path"]
                if key.startswith("R") or name == f"Circuits.{key}.correct":
                    required_statements.add(name)
                if not IDENTIFIER.fullmatch(name):
                    print(f"Unsupported declaration name {name!r}")
                    failed.add(name)
                    continue
                if name in conflicting:
                    continue
                if name in paths and paths[name] != path:
                    print(f"Conflicting citation paths for {name}: {paths.pop(name)} and {path}")
                    declarations.pop(name)
                    conflicting.add(name)
                    failed.add(name)
                    continue
                try:
                    declarations[name] = module_name(path, roots)
                    paths[name] = path
                    revision = citation.get("revision") or ""
                    if revision != commit.revision and REVISION.fullmatch(revision):
                        existing_pins[revision].add((path, name))
                except ValueError as error:
                    print(error)
                    failed.add(name)
        proof_inputs = ProofInputs(commit.revision, commit.blobs, read)
        fingerprints = {name: proof_inputs.fingerprint(path) for name, path in paths.items()}
        context = proof_inputs.context

    audit_cache = AuditCache(args.audit_cache)
    observed = {} if args.recheck else saved_receipts(
        by_id.values(), audit_cache, commit, paths, fingerprints, context, version,
    )
    if not args.recheck:
        legacy = audit_cache.find_legacy_definitions(fingerprints, required_statements)
        observed = {**legacy, **observed}
    remaining = {name: module for name, module in declarations.items() if name not in observed}
    reused = len(observed)
    earlier = set()
    if remaining:
        earlier = set(remaining) & audit_cache.checked_declarations()
        earlier.update(name for record in by_id.values() for _, _, path, name, _, _ in verification_checks(record)
                       if name in remaining and paths[name] == path)
    print(f"Reused {reused} passing audit receipts. Scheduled {len(remaining) - len(earlier)} first-time checks "
          f"and {len(earlier)} rechecks.")
    if remaining:
        env = os.environ.copy()
        env.pop("LEAN_PATH", None)
        toolchain_bin = commit.root / ".lake" / f"lean-{version}-linux/bin"
        if (toolchain_bin / "lake").is_file():
            env["PATH"] = str(toolchain_bin) + os.pathsep + env.get("PATH", os.defpath)
        reused_cache = args.reuse_copied_cache.resolve() if args.reuse_copied_cache else None

        def save_completed(results):
            receipts = {name: dict(receipt, revision=commit.revision) for name, receipt in results.items()}
            audit_cache.remember((fingerprints[name], name, receipt) for name, receipt in receipts.items())
            observed.update(receipts)

        total_batches = (len(remaining) + args.batch_size - 1) // args.batch_size
        with lean_worktree(commit, args.worktree_parent or commit.root.parent, reused_cache) as checkout:
            check_pinned_packages(checkout)
            for index, group in enumerate(batches(list(remaining.items()), args.batch_size), 1):
                audit(checkout, wrapper, dict(group), env, args.timeout, checkpoint=save_completed)
                print(f"Lean batch {index}/{total_batches}: {len(observed) - reused} new declarations passed.",
                      flush=True)
    failed.update(declarations.keys() - observed.keys())
    rechecked = len(earlier & observed.keys())
    print(f"Passed {len(observed) - reused - rechecked} first-time checks and {rechecked} rechecks. Reused {reused}. "
          f"Failed or incomplete: {len(failed)}.")
    equivalents = defaultdict(set)
    for revision, requests in existing_pins.items():
        audited = {(path, name) for path, name in requests if name in observed}
        if not audited:
            continue
        for name in matching_inputs(commit, revision, audited, fingerprints, context):
            equivalents[name].add(revision)
    for name, revisions in equivalents.items():
        observed[name] = dict(observed[name], equivalent_revisions=revisions)
    return observed, version


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--database", type=Path, default=ROOT)
    parser.add_argument("--lean", type=Path, default=ROOT.parent / "machine-proofs")
    parser.add_argument("--kernels", type=Path, default=ROOT.parent / "kernels")
    parser.add_argument("--lean-commit", required=True)
    parser.add_argument("--kernels-commit")
    parser.add_argument("--capped-build", type=Path,
                        default=os.environ.get("RELEASE_LEAN_BUILD_WRAPPER"))
    parser.add_argument("--journals", type=Path,
                        default=os.environ.get("RELEASE_SUBMISSION_JOURNALS"))
    parser.add_argument("--worktree-parent", type=Path)
    parser.add_argument("--reuse-copied-cache", type=Path,
                        help="saved disposable .lake copy for this commit under the worktree parent")
    parser.add_argument("--audit-cache", type=Path,
                        default=os.environ.get("RELEASE_AUDIT_CACHE"),
                        help="private SQLite file for completed declaration checks")
    parser.add_argument("--recheck", action="store_true", help="replay Lean even if an unchanged check is saved")
    parser.add_argument("--batch-size", type=int, default=32)
    parser.add_argument("--timeout", type=int, default=3600)
    parser.add_argument("--target", action="append", default=[])
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args(argv)
    if args.batch_size < 1 or args.timeout < 1:
        parser.error("batch size and timeout must be positive")
    if not args.check_only and not args.kernels_commit:
        parser.error("--kernels-commit is required when updating the database")
    database, lean = args.database.resolve(), args.lean.resolve()
    if not args.capped_build:
        parser.error("provide --capped-build or RELEASE_LEAN_BUILD_WRAPPER")
    if not args.check_only and (not args.journals or not args.journals.is_dir()):
        parser.error("provide the submission journal directory with --journals")
    wrapper = args.capped_build.resolve()
    journals = args.journals
    cache_path = args.audit_cache
    if cache_path is None:
        release = lean.parent / "release"
        cache_root = (release if release.is_dir()
                      else Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "opentanuki")
        cache_path = cache_root / "lean-audit-cache.sqlite3"
    args.audit_cache = cache_path.resolve()
    args.audit_cache.parent.mkdir(parents=True, exist_ok=True)
    with args.audit_cache.with_suffix(args.audit_cache.suffix + ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        return run_release(args, database, lean, wrapper, journals)


def run_release(args, database, lean, wrapper, journals):
    commit = Commit(lean, args.lean_commit)
    native = Commit(args.kernels.resolve(), args.kernels_commit) if args.kernels_commit else None
    by_id, pending, pinned = {}, {}, {}
    proof_pins, kernel_pins, kernels_kept, skipped = 0, 0, 0, 0
    prior_kernels = {}
    open_journals = journal_names(journals)
    for path, raw, record in records(database):
        key = record["id"]
        by_id[key] = record
        if args.target and key not in args.target:
            continue
        if blocked(open_journals, key, path) or record.get("lifecycle", {}).get("status", "active") != "active":
            continue
        updates, proofs = [], []
        if native and path.parent.name == "kernels" and record.get("source"):
            source = record["source"]
            revision = source.get("revision") or ""
            if revision != native.revision and native.routine_unchanged(source):
                if revision not in prior_kernels:
                    prior_kernels[revision] = None
                    if REVISION.fullmatch(revision):
                        try:
                            prior_kernels[revision] = Commit(native.root, revision)
                        except subprocess.CalledProcessError:
                            pass
                prior = prior_kernels[revision]
                if prior and prior.routine_files(source) == native.routine_files(source):
                    kernels_kept += 1
                else:
                    updates.append((("source",), native.revision))
                    kernel_pins += 1
        if path.parent.name != "verifications":
            for route, citation in citations(record):
                members = list(declaration_citations(citation))
                paths = {citation["path"], *(member["path"] for member in members)}
                if not all(commit.unchanged(path) for path in paths):
                    skipped += 1
                    continue
                if citation.get("revision") != commit.revision:
                    updates.append((route, commit.revision))
                    proof_pins += 1
                proofs.extend(members)
        if updates:
            pinned[key] = (path, raw, updates)
        if proofs:
            pending[key] = (path, raw, record, proofs)
    print(f"Lean revision {commit.revision}. Eligible new pins: {proof_pins} formalizations, {kernel_pins} kernels.")
    print(f"Skipped {skipped} formalization citations with absent or changed files.")
    failed = set()
    selection_misses = set(args.target) - pending.keys()
    for key in sorted(selection_misses):
        print(f"No eligible declaration for {key}")
    observed, version = verify_declarations(args, commit, wrapper, pending, by_id, failed)
    if args.check_only:
        return int(bool(failed or selection_misses))

    previous = existing_correspondences(by_id.values())
    previously_verified = {entry for record in by_id.values() for entry in passed_targets(record)}
    recorded = defaultdict(set)
    for verification_record in by_id.values():
        for revision, key, path, name, coverage, receipt in verification_checks(verification_record):
            recorded[revision, key, path, name].add(target_contents(coverage, receipt))
    written = {}
    stable_pins, kept = set(), 0
    for key, (path, raw, updates) in pinned.items():
        record = by_id[key]
        located = dict(citations(record))
        stable = {route for route, _ in updates if route in located and unchanged_audited_pin(
            record, located[route], observed, recorded, by_id, previous,
        )}
        for route in stable:
            stable_pins.update((key, proof["path"], proof["declaration"])
                               for proof in declaration_citations(located[route]))
        updates = [(route, revision) for route, revision in updates if route not in stable]
        updates, preserved = preserve_verified_pins(
            record, updates, previously_verified, observed, by_id, previous,
        )
        kept += preserved
        if not updates:
            continue
        updated = edit_revisions(raw, updates)
        if blocked(journal_names(journals), key, path):
            print(f"Skipped open journal: {key}")
            continue
        try:
            write_atomic(path, raw, updated)
            written[key] = updated
        except (FileNotFoundError, ValueError) as error:
            print(error)
    print(f"Kept {len(stable_pins)} unchanged verified declaration citations and {kernels_kept} unchanged kernel pins.")
    print(f"Kept {kept} previously verified citations whose updated checks did not establish full scope.")
    targets = []
    for key, (path, raw, record, proofs) in pending.items():
        if blocked(journal_names(journals), key, path):
            continue
        expected_raw = written.get(key, raw)
        try:
            if path.read_text(encoding="utf-8") != expected_raw:
                continue
        except FileNotFoundError:
            continue
        kind = {"R": "result", "C": "circuit", "A": "algorithm", "I": "implementation"}.get(key[0])
        if kind is None:
            continue
        chosen = None
        for citation in proofs:
            name = citation["declaration"]
            if name not in observed:
                continue
            checked = observed[name]
            if "statement" not in checked:
                continue
            coverage = scope(record, citation, checked["statement"], by_id, previous)
            if coverage is None:
                continue
            if ((key, citation["path"], name) in stable_pins
                    or target_contents(coverage, checked) in recorded[commit.revision, key, citation["path"], name]):
                if coverage["coverage"] == "full":
                    chosen = None
                    break
                continue
            outcome = {"outcome": "passed", "observed_axioms": checked["axioms"]}
            if checked["revision"] != commit.revision:
                outcome["notes"] = f"The declaration and its build inputs match the checked revision {checked['revision']}."
            chosen = ({kind: key, "path": citation["path"], "declaration": name,
                       "formal_statement": checked["statement"], "scope": coverage}, outcome)
            if coverage["coverage"] == "full":
                break
        if chosen:
            targets.append(chosen)
    for chunk in batches(targets, args.batch_size):
        key = allocate_verification(database / "verifications", commit.revision, version, chunk)
        print(f"{key}: {len(chunk)} verified targets")
    print(f"Wrote {len(written)} pinned records and {len(targets)} verification targets.")
    return int(bool(failed or selection_misses))


if __name__ == "__main__":
    raise SystemExit(main())
