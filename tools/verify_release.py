"""Pin release evidence and record successful Lean checks at an explicit commit.

Each run does only the work that its changed inputs require. Lean builds run in a persistent verification
worktree whose build cache survives between runs, so Lake rebuilds only the modules whose sources changed.
Parsed records come from a private cache keyed by file contents, and Git's index tells which working-tree files
differ from a commit, so unchanged kernel routines and Lean sources are not read again.
"""

import argparse
from bisect import bisect_left
from collections import defaultdict
from contextlib import closing, contextmanager
from datetime import date
import fcntl
from functools import cached_property
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import pickle
import re
import shlex
import shutil
import signal
import sqlite3
import subprocess
import sys
import tempfile
import tomllib

import yaml

from .catalogue import ROOT, validate
from .publication import passed_targets
from . import statements
from .release_audit_cache import AXIOMS as ALLOWED_AXIOMS
from .release_audit_cache import AuditCache, ProofInputs, REVISION, git_blobs, verification_checks

LEAN_REFERENCE = "P000500"
# the source of a file of lean-proofs at the run's commit, or None; run_release sets it
LEAN_SOURCE = None
ADOPTED = re.compile(r"results/([A-Za-z0-9]+)/(R\d{6,})/Main\.lean")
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
# Git attributes that can make Git's comparison differ from a comparison of raw bytes.
CONVERSIONS = ("text", "eol", "crlf", "filter", "ident", "working-tree-encoding")
# The C loader builds the same objects as yaml.SafeLoader; it is about ten times faster.
FAST_LOADER = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
RECORD_CACHE_FORMAT = "verify-release-records-v1"
SEED_STAMP = "verification-seed.json"
SEED_PASSES = 4


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args])


def git_paths(root, *args, data=None):
    """Run a Git command that prints NUL-separated paths and return them as strings."""
    command = ["git", "--no-optional-locks", "-c", "core.fsmonitor=false", "-C", str(root), *args]
    output = subprocess.run(command, input=data, capture_output=True, check=True).stdout
    return [os.fsdecode(path) for path in output.split(b"\0") if path]


class Commit:
    def __init__(self, root, ref):
        self.root = root
        self.revision = git(root, "rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()
        self.algorithm = git(root, "rev-parse", "--show-object-format").decode().strip()
        self.blobs = {}
        self.irregular = set()
        for entry in git(root, "ls-tree", "-rz", self.revision).split(b"\0"):
            if entry:
                metadata, name = entry.split(b"\t", 1)
                mode, kind, oid = metadata.decode().split()
                if kind == "blob" and mode in {"100644", "100755"}:
                    self.blobs[os.fsdecode(name)] = oid
                else:
                    self.irregular.add(os.fsdecode(name))

    @cached_property
    def worktree_changes(self):
        """Return the sorted paths whose working-tree state may differ from this commit, or None.

        Git compares the working tree with the commit through its index, so it reads only the files whose size
        or timestamps changed. The paths cover modified, deleted, added, and untracked files, ignored files
        included, together with the commit's symbolic links and submodules. The answer is None when Git cannot
        vouch for byte equality, for example under content filters, line-ending conversion, or index flags, or
        outside a Git checkout. Every path that the answer names, or every path when it is None, is then
        compared byte by byte as before. The snapshot is taken once, at the first question.
        """
        revision, irregular = getattr(self, "revision", None), getattr(self, "irregular", None)
        if revision is None or irregular is None:
            return None
        try:
            autocrlf = subprocess.run(["git", "-C", str(self.root), "config", "--get", "core.autocrlf"],
                                      capture_output=True).stdout.strip().lower()
            if autocrlf not in (b"", b"false"):
                return None
            index = git_paths(self.root, "ls-files", "-v", "-z")
            if any(not entry.startswith("H ") for entry in index):
                return None
            names = b"".join(os.fsencode(entry[2:]) + b"\0" for entry in index)
            attributes = git_paths(self.root, "check-attr", "-z", "--stdin", *CONVERSIONS, data=names)
            if any(value not in ("unspecified", "unset") for value in attributes[2::3]):
                return None
            changed = git_paths(self.root, "diff", "--name-only", "-z", "--no-renames", "--no-relative",
                                "--no-ext-diff", "--no-textconv", "--ignore-submodules=none", revision, "--")
            untracked = git_paths(self.root, "ls-files", "-z", "--others", "--directory")
        except (OSError, subprocess.CalledProcessError):
            return None
        return sorted({*changed, *untracked, *irregular})

    def confirmed(self, names, folder=None):
        """Tell whether Git vouches that the named committed files are unchanged and the folder holds no others."""
        changes = self.worktree_changes
        if changes is None:
            return False
        for name in names:
            position = bisect_left(changes, name)
            if position < len(changes) and changes[position] == name:
                return False
        if folder:
            position = bisect_left(changes, folder)
            if position < len(changes) and changes[position].startswith(folder):
                return False
        return True

    def unchanged(self, name):
        path = PurePosixPath(name)
        if path.is_absolute() or ".." in path.parts or name not in self.blobs:
            return False
        if self.confirmed([name]):
            return True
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
        if self.confirmed(dependencies, folder):
            return True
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


def parse_yaml(raw):
    """Parse one file with the C loader and fall back to the pure-Python loader if the C loader fails.

    Both loaders build the same objects from every record in the catalogue. The fallback keeps the pure-Python
    loader's error for a file that neither loader accepts.
    """
    if FAST_LOADER is not yaml.SafeLoader:
        try:
            return yaml.load(raw, Loader=FAST_LOADER)
        except Exception:
            pass
    return yaml.safe_load(raw)


class RecordCache:
    """Keep parsed records in a private SQLite file, keyed by each file's path and the digest of its text.

    The digest also covers the cache format, the PyYAML and Python versions, and the loader, so an upgrade
    parses every file again. Rows are pickled, which preserves the exact objects the loader built, so the
    file must stay private to the release pipeline, like the audit cache beside it.
    """

    def __init__(self, path, root):
        self.path = Path(path)
        self.root = str(root)
        self.salt = json.dumps([RECORD_CACHE_FORMAT, yaml.__version__, FAST_LOADER.__name__,
                                list(sys.version_info[:2])]).encode()
        self.path.parent.mkdir(parents=True, exist_ok=True)
        os.close(os.open(self.path, os.O_CREAT | os.O_RDWR, 0o600))
        with closing(sqlite3.connect(self.path, timeout=120)) as db, db:
            db.execute("""CREATE TABLE IF NOT EXISTS records (
                root TEXT NOT NULL, path TEXT NOT NULL, digest TEXT NOT NULL, data BLOB NOT NULL,
                PRIMARY KEY (root, path)
            )""")

    def digest(self, raw):
        return hashlib.sha256(self.salt + b"\0" + raw.encode("utf-8", "surrogatepass")).hexdigest()

    def load(self):
        with closing(sqlite3.connect(self.path, timeout=120)) as db:
            rows = db.execute("SELECT path, digest, data FROM records WHERE root=?", (self.root,))
            return {path: (digest, data) for path, digest, data in rows}

    def save(self, fresh, stale):
        with closing(sqlite3.connect(self.path, timeout=120)) as db, db:
            db.executemany("INSERT OR REPLACE INTO records VALUES (?, ?, ?, ?)",
                           ((self.root, path, digest, data) for path, digest, data in fresh))
            db.executemany("DELETE FROM records WHERE root=? AND path=?", ((self.root, path) for path in stale))


def records(root, cache=None):
    """Yield the path, text, and parsed data of every catalogue record, in a stable order.

    Every file is read, because the text is compared again before a record is rewritten. Parsing is the slow
    step, so with a cache only the files whose text changed since an earlier run are parsed; the others are
    loaded from the cache.
    """
    files = []
    for pattern in ("*/*.yml", "*/*/*.yml"):
        files.extend(sorted(root.glob(pattern)))
    stored = cache.load() if cache else {}
    entries, fresh, present = [], [], set()
    for file in files:
        try:
            raw = file.read_text(encoding="utf-8")
        except FileNotFoundError:
            continue
        if cache:
            name = file.relative_to(root).as_posix()
            digest = cache.digest(raw)
            present.add(name)
            saved = stored.get(name)
            if saved and saved[0] == digest:
                data = pickle.loads(saved[1])
            else:
                data = parse_yaml(raw)
                fresh.append((name, digest, pickle.dumps(data, protocol=pickle.HIGHEST_PROTOCOL)))
        else:
            data = parse_yaml(raw)
        entries.append((file, raw, data))
    if cache and (fresh or stored.keys() - present):
        cache.save(fresh, stored.keys() - present)
    for file, raw, data in entries:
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


def cache_entries(commit, target):
    """Pair the main checkout's build folder and packages with their places under a new `.lake` folder.

    The sources are resolved first, so a package that the main checkout links to is copied as a folder. A
    symbolic link inside a source that points outside it would make the copy depend on the main checkout, so
    it stops the copy.
    """
    cache = commit.root / ".lake"
    entries = [(cache / "build", target / "build")]
    entries += [(package, target / "packages" / package.name) for package in sorted((cache / "packages").iterdir())]
    resolved = []
    for entry, destination in entries:
        source = entry.resolve(strict=True)
        for path in source.rglob("*"):
            if path.is_symlink() and (os.path.isabs(os.readlink(path))
                                       or not path.resolve().is_relative_to(source)):
                raise ValueError(f"build cache link escapes the copy: {path}")
        resolved.append((source, destination))
    return resolved


def seed_build_cache(commit, checkout):
    """Copy the main checkout's build cache into a new verification worktree, once.

    A worktree whose stamp records a completed seed is never copied into again. Otherwise one full copy runs,
    followed by `cp -u` passes until a pass copies nothing, so a file that a concurrent build rewrote during
    the first pass is refreshed. The copies run at the lowest best-effort disk priority. Each copied package
    then refreshes its Git index once, so that later checks of its pinned revision read only changed files.
    The stamp, written last, records the toolchain and package manifest that the cache was built for. An
    interrupted seed leaves no stamp and starts again with a full copy.
    """
    stamp = checkout / ".lake" / SEED_STAMP
    inputs = {name: commit.blobs[name] for name in ("lean-toolchain", "lake-manifest.json")}
    if stamp.exists():
        if json.loads(stamp.read_text()).get("inputs") != inputs:
            raise ValueError(f"The verification worktree {checkout} was seeded for another toolchain or manifest")
        return False
    for name in inputs:
        if (checkout / name).read_bytes() != (commit.root / name).read_bytes():
            raise ValueError(f"{name} differs from the source of the offline build cache")
    target = checkout / ".lake"
    (target / "packages").mkdir(parents=True, exist_ok=True)
    entries = cache_entries(commit, target)
    print(f"Seeding the verification worktree {checkout} from {commit.root / '.lake'}, once.", flush=True)
    copy = (["ionice", "-c2", "-n7"] if shutil.which("ionice") else []) + ["cp", "-a", "--reflink=auto", "-T"]
    for source, destination in entries:
        subprocess.run([*copy, "--", str(source), str(destination)], check=True)
    for _ in range(SEED_PASSES):
        refreshed = [subprocess.run([*copy, "-u", "-v", "--", str(source), str(destination)],
                                    check=True, capture_output=True).stdout.strip()
                     for source, destination in entries]
        if not any(refreshed):
            break
    else:
        print(f"Files of {commit.root / '.lake'} changed during every pass of the seed, so a build there was "
              "probably running; Lake rebuilds any module whose recorded trace no longer matches its inputs.")
    for package in sorted((target / "packages").iterdir()):
        if (package / ".git").exists():
            subprocess.run(["git", "-C", str(package), "update-index", "-q", "--refresh"], capture_output=True)
    record = {"inputs": inputs, "source": str(commit.root), "revision": commit.revision,
              "date": date.today().isoformat()}
    temporary = stamp.with_name(stamp.name + ".tmp")
    temporary.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    temporary.replace(stamp)
    return True


def worktree_location(commit, parent):
    """Name the persistent worktree after the toolchain and package manifest that fix its packages."""
    key = hashlib.sha256(f"{commit.blobs['lean-toolchain']} {commit.blobs['lake-manifest.json']}".encode())
    return Path(parent) / f"lean-verification-{key.hexdigest()[:16]}"


def common_dir(root):
    return Path(git(root, "rev-parse", "--path-format=absolute", "--git-common-dir").decode().strip()).resolve()


@contextmanager
def persistent_worktree(commit, parent):
    """Check the commit out in a long-lived worktree whose build cache persists between runs.

    The worktree is added once with `git worktree add --lock` and its `.lake` is seeded once from the main
    checkout. Later runs only move it to the selected commit with `git checkout --detach`, so Lake rebuilds
    just the modules whose sources changed. A new toolchain or package manifest selects a new worktree, and
    the old one stays for an operator to remove. A lock file beside the worktree keeps concurrent runs apart.
    Nothing here deletes or cleans a build cache: a worktree that cannot be used stops the run with a message.
    """
    location = worktree_location(commit, parent)
    location.parent.mkdir(parents=True, exist_ok=True)
    with open(location.with_name(location.name + ".lock"), "a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not location.exists():
            git(commit.root, "worktree", "add", "--quiet", "--detach", "--lock", "--reason",
                "persistent release verification worktree", str(location), commit.revision)
        else:
            try:
                top = Path(git(location, "rev-parse", "--show-toplevel").decode().strip()).resolve()
                shared = common_dir(location)
            except subprocess.CalledProcessError:
                top = shared = None
            if top != location.resolve() or shared != common_dir(commit.root):
                raise ValueError(f"{location} is not a worktree of {commit.root}; move it aside and run again")
        git(location, "checkout", "--quiet", "--detach", "--force", commit.revision)
        if git(location, "rev-parse", "HEAD").decode().strip() != commit.revision:
            raise ValueError(f"The verification worktree {location} is not at {commit.revision}")
        modified = git_paths(location, "status", "--porcelain", "-z", "--untracked-files=no")
        stray = [path for path in git_paths(location, "ls-files", "-z", "--others", "--directory")
                 if path.split("/", 1)[0] != ".lake"]
        if modified or stray:
            raise ValueError(f"The verification worktree {location} holds files outside the commit: "
                             f"{', '.join((modified + stray)[:10])}")
        seed_build_cache(commit, location)
        yield location


@contextmanager
def lean_worktree(commit, parent, reused_cache=None, persistent=None):
    """Provide a checkout of the commit with a build cache.

    With `persistent`, the folder of the persistent worktrees, this is the long-lived worktree described in
    `persistent_worktree`. Without it, a disposable worktree receives a full copy of the main checkout's
    build cache and is removed afterwards, which costs a copy of the whole cache on every run.
    """
    if persistent is not None:
        if reused_cache:
            raise ValueError("A reused disposable cache cannot be combined with the persistent worktree")
        with persistent_worktree(commit, persistent) as checkout:
            yield checkout
        return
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
                (copied / "packages").mkdir(parents=True)
                for source, destination in cache_entries(commit, copied):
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
    """Build in batches and isolate failed builds or audits without repeating successful builds.

    Lake writes each `.hash` file together with its artifact, so in a build cache that only Lake writes, the
    hashes it trusts are current. Rehashing every artifact on each call (`--rehash`) would instead reread the
    whole import closure, Mathlib included, on every build. The audit file lives outside the worktree, so an
    interrupted run leaves nothing in the persistent checkout.
    """
    if not requests:
        return {}
    prefix = [str(wrapper), "--lake", f"--dir={checkout}"]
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
                                             prefix="verify-release-audit-") as file:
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


class _Maps:
    def __init__(self, by_id):
        self.by_id = by_id

    def map_record(self, key):
        return self.by_id[key]


def canonical_scope(record, citation, by_id):
    """Full coverage when the cited theorem is stated exactly as the canonical statement of the record.

    tools/statements.py generates the theorem header from the record's own fields. A module of lean-proofs that
    proves a result under its ID, results/<Family>/<Rid>/Main.lean with the theorem <Family>.<Rid>.main, carries
    that header verbatim when it was written from the record, and the header's names are fully qualified, so the
    elaborated statement is the record's claim. The audit separately checks that the declaration builds with the
    allowed axioms. Any difference in the text leaves the decision to the other rules."""
    match = ADOPTED.fullmatch(str(citation.get("path", "")))
    if not match or LEAN_SOURCE is None or citation.get("declaration") != f"{match[1]}.{match[2]}.main" \
            or match[2] != record["id"]:
        return None
    text = LEAN_SOURCE(citation["path"])
    if text is None:
        return None
    try:
        claim = statements.claim(record, by_id[record["map"]])
        expected = statements.expected(claim, _Maps(by_id))
    except (statements.ClaimError, KeyError):
        return None
    source = " ".join(text.split())
    for header in expected.headers or [expected.header]:
        text = " ".join(header.removesuffix(" := by").split()) + " :="
        if text in source:
            return {"coverage": "full", "statement": record["statement"],
                    "correspondence": "The theorem's statement is the canonical statement that the record's map, "
                    "instance, model, measure, relation, value, and scope determine: "
                    + " ".join(header.removeprefix("theorem main ").removesuffix(" := by").split())}
    return None


def implied_assumption(assumption, record, by_id):
    """Whether the record's own scope implies an assumption of the circuit that witnesses it, although the record
    does not list it: the record's domain fixes the domain and its characteristic, a field of characteristic c has
    every integer prime to c invertible (every nonzero integer when c = 0), and an invertible integer makes each of
    its divisors invertible."""
    predicate = assumption.get("predicate")
    # the record's domain is the domain of the map's base ring, so it decides assumptions about that ring alone
    base = by_id.get(record.get("map"), {}).get("base_ring")
    domain = by_id.get(record.get("domain") or "", {}) if assumption.get("parameter") == base else {}
    if predicate == "equals-domain":
        return bool(domain) and assumption.get("domain") == record.get("domain")
    if predicate == "characteristic-equal":
        return domain.get("characteristic") is not None and domain.get("characteristic") == assumption.get("value")
    if predicate == "invertible" and isinstance(assumption.get("value"), int) and assumption["value"] > 0:
        n = assumption["value"]
        c = domain.get("characteristic")
        if domain.get("type") in ("field", "finite-field") and isinstance(c, int) and (c == 0 or n % c != 0):
            return True
        return any(a.get("predicate") == "invertible" and a.get("parameter") == assumption.get("parameter")
                   and isinstance(a.get("value"), int) and a["value"] > 0 and a["value"] % n == 0
                   for a in record.get("assumptions", []))
    return False


def scope(record, citation, statement, by_id, previous):
    key = record["id"]
    if key.startswith("R"):
        canonical = canonical_scope(record, citation, by_id)
        if canonical:
            return canonical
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
        # a unit-sphere model asks for correctness on the inputs of squared norm 1 alone, and lint checks that a
        # circuit's input domain under such a model is exactly that sphere
        sphere = by_id.get(record["model"]["id"], {}).get("slug", "").startswith("unit-sphere-")
        full_domain = ((sphere or not circuit.get("input_domain")) and (sphere or not algorithm.get("input_domain"))
                       and not circuit.get("nonvanishing") and not algorithm.get("nonvanishing")
                       and (circuit.get("domain") or algorithm.get("domain")) in (None, record.get("domain"))
                       and all(a in stated or implied_assumption(json.loads(a), record, by_id) for a in restrictions))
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
        persistent = None
        if not reused_cache and not getattr(args, "disposable_worktree", False):
            persistent = Path(args.worktree_parent or Path(args.audit_cache).parent).resolve()

        def save_completed(results):
            receipts = {name: dict(receipt, revision=commit.revision) for name, receipt in results.items()}
            audit_cache.remember((fingerprints[name], name, receipt) for name, receipt in receipts.items())
            observed.update(receipts)

        total_batches = (len(remaining) + args.batch_size - 1) // args.batch_size
        with lean_worktree(commit, args.worktree_parent or commit.root.parent, reused_cache, persistent) as checkout:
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
    parser.add_argument("--worktree-parent", type=Path,
                        help="folder of the persistent verification worktree (default: the audit cache's folder)")
    parser.add_argument("--disposable-worktree", action="store_true",
                        help="copy the whole build cache into a temporary worktree instead, as earlier versions did")
    parser.add_argument("--reuse-copied-cache", type=Path,
                        help="saved disposable .lake copy for this commit under the worktree parent; "
                             "implies --disposable-worktree")
    parser.add_argument("--audit-cache", type=Path,
                        default=os.environ.get("RELEASE_AUDIT_CACHE"),
                        help="private SQLite file for completed declaration checks")
    parser.add_argument("--record-cache", type=Path,
                        default=os.environ.get("RELEASE_RECORD_CACHE"),
                        help="private SQLite file of parsed records (default: beside the audit cache)")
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
    args.record_cache = (args.record_cache or args.audit_cache.parent / "record-parse-cache.sqlite3").resolve()
    with args.audit_cache.with_suffix(args.audit_cache.suffix + ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        return run_release(args, database, lean, wrapper, journals)


def run_release(args, database, lean, wrapper, journals):
    global LEAN_SOURCE
    commit = Commit(lean, args.lean_commit)

    def lean_source(path):
        oid = commit.blobs.get(path)
        return git(commit.root, "cat-file", "blob", oid).decode("utf-8", "replace") if oid else None
    LEAN_SOURCE = lean_source
    native = Commit(args.kernels.resolve(), args.kernels_commit) if args.kernels_commit else None
    by_id, pending, pinned = {}, {}, {}
    proof_pins, kernel_pins, kernels_kept, skipped = 0, 0, 0, 0
    prior_kernels = {}
    open_journals = journal_names(journals)
    cache_path = getattr(args, "record_cache", None)
    # A cache inside the catalogue could arrive with a contribution, so it is never read there.
    record_cache = (RecordCache(cache_path, database)
                    if cache_path and not Path(cache_path).resolve().is_relative_to(database.resolve()) else None)
    for path, raw, record in records(database, record_cache):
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
