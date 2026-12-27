"""Cache successful Lean audits by the inputs of the declaration's module."""

from contextlib import closing, contextmanager
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import sqlite3
import subprocess
import tomllib

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REFERENCE = "P000500"
REVISION = re.compile(r"[0-9a-f]{40}|[0-9a-f]{64}")
NAME = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")
TRIVIA = re.compile(r"\s+|--[^\n]*")
COMMENT = re.compile(r"/-|-/")
# These commands can depend on inputs outside the recorded import graph.
EXTERNAL_INPUT = re.compile(r"\b(?:include_str|include_bytes|run_cmd|run_elab|extern|implemented_by)\b|"
                            r"\bIO\.(?:FS|Process)\b|(?m:^\s*#eval\b)")


class UntrackedInputs(ValueError):
    """The checked source may read an input that Git does not identify."""


def digest(data):
    raw = json.dumps(data, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(raw).hexdigest()


def skip_trivia(text, start):
    while start < len(text):
        if text.startswith("/-", start):
            depth = 1
            for match in COMMENT.finditer(text, start + 2):
                depth += 1 if match[0] == "/-" else -1
                if depth == 0:
                    start = match.end()
                    break
            else:
                raise ValueError("unterminated Lean block comment")
        else:
            match = TRIVIA.match(text, start)
            if not match:
                break
            start = match.end()
    return start


def imports(text):
    """Read the plain module names in a Lean header, including multiline imports."""
    text = text.lstrip("\ufeff")
    start = skip_trivia(text, 0)

    def consume(keyword, position):
        match = NAME.match(text, position)
        return skip_trivia(text, match.end()) if match and match[0] == keyword else position

    start = consume("module", start)
    start = consume("prelude", start)
    while start < len(text):
        position = consume("public", start)
        position = consume("meta", position)
        imported = consume("import", position)
        if imported == position:
            return
        imported = consume("all", imported)
        name = NAME.match(text, imported)
        if not name or (name.end() < len(text) and text[name.end()] in ".«»"):
            raise ValueError("unsupported module name in Lean import")
        yield name[0]
        start = skip_trivia(text, name.end())


def under(name, root):
    return name == root or name.startswith(root + ".")


def matches_glob(name, glob):
    if glob.endswith(".*"):
        return under(name, glob[:-2])
    if glob.endswith(".+"):
        return name.startswith(glob[:-1])
    return name == glob


@contextmanager
def git_blobs(repository):
    """Read Git blobs from one process, without switching or reading live source files."""
    with subprocess.Popen(["git", "-C", str(repository), "cat-file", "--batch"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        def read(oid):
            proc.stdin.write(oid.encode("ascii") + b"\n")
            proc.stdin.flush()
            header = proc.stdout.readline().split()
            if len(header) != 3 or header[1] != b"blob":
                raise ValueError(f"Git blob {oid} could not be read")
            size = int(header[2])
            raw = proc.stdout.read(size)
            if len(raw) != size or proc.stdout.read(1) != b"\n":
                raise ValueError(f"Git blob {oid} was incomplete")
            return raw
        try:
            yield read
        finally:
            proc.stdin.close()


class ProofInputs:
    """Fingerprint committed Lean source and its recursively imported local modules."""

    def __init__(self, revision, blobs, read_blob):
        self.revision = revision
        self.blobs = blobs
        self.read_blob = read_blob
        self.fingerprints = {}
        self.visiting = set()
        self.libraries = []
        self.module_paths = {}
        manifest = json.loads(read_blob(blobs["lake-manifest.json"]))
        config = tomllib.loads(read_blob(blobs["lakefile.toml"]).decode())
        self.pinned = (not {"lakefile.lean", ".gitmodules"} & blobs.keys()
                       and all(package.get("type") == "git" and REVISION.fullmatch(package.get("rev", ""))
                               for package in manifest["packages"]))
        config.pop("defaultTargets", None)
        for library in config.pop("lean_lib", []):
            source = PurePosixPath(library.get("srcDir", "."))
            roots = library.get("roots", [library["name"]])
            globs = library.pop("globs", roots)
            self.libraries.append((source, roots, globs, library))
        # Changing default targets, adding a separate library, or registering
        # unrelated modules does not change the build of a requested module.
        self.context = digest(["lean-release-audit-v1", blobs["lean-toolchain"], blobs["lake-manifest.json"],
                               config, sorted(AXIOMS)])
        for path in blobs:
            if not path.endswith(".lean"):
                continue
            source_path = PurePosixPath(path)
            for directory, _, _, _ in self.libraries:
                if source_path.is_relative_to(directory):
                    name = ".".join(source_path.relative_to(directory).with_suffix("").parts)
                    self.module_paths.setdefault(name, set()).add(path)

    def fingerprint(self, path):
        if not self.pinned or path not in self.blobs:
            return None
        try:
            return self.module_fingerprint(path)
        except UntrackedInputs:
            return None
        except (UnicodeError, ValueError, RecursionError):
            # If the dependency closure is uncertain, reuse only for this immutable commit.
            return digest([self.context, self.revision, path])

    def module_fingerprint(self, path):
        if path in self.fingerprints:
            return self.fingerprints[path]
        if path in self.visiting:
            raise ValueError("cycle in Lean imports")
        self.visiting.add(path)
        try:
            source = self.read_blob(self.blobs[path]).decode()
            if EXTERNAL_INPUT.search(source):
                raise UntrackedInputs("module may use an external input")
            dependencies = []
            for module in imports(source):
                paths = self.module_paths.get(module, ())
                if len(paths) > 1:
                    raise ValueError(f"ambiguous local Lean module: {module}")
                if paths:
                    dependencies.append(self.module_fingerprint(next(iter(paths))))
            source_path = PurePosixPath(path)
            registration = []
            for directory, roots, globs, library in self.libraries:
                if source_path.is_relative_to(directory):
                    name = ".".join(source_path.relative_to(directory).with_suffix("").parts)
                    matched = any(matches_glob(name, glob) for glob in globs)
                    local = matched or any(under(name, root) for root in roots)
                    buildable = matched or any(under(name, root) and any(matches_glob(root, glob) for glob in globs)
                                               for root in roots)
                    if local or buildable:
                        registration.append((library, local, buildable))
            if not registration:
                raise ValueError(f"unsupported Lake registration for {path}")
            result = digest([self.context, path, self.blobs[path], registration, dependencies])
            self.fingerprints[path] = result
            return result
        finally:
            self.visiting.remove(path)


def verification_checks(record):
    """Yield axiom checks actually recorded for this proof-assistant source."""
    source = record.get("source", {})
    revision = source.get("revision", "")
    if (record.get("method") != "proof-assistant" or source.get("reference") != REFERENCE
            or not REVISION.fullmatch(revision) or record.get("checker", {}).get("name", "").lower() != "lean"
            or record.get("lifecycle", {}).get("status", "active") != "active"):
        return
    multiple = "targets" in record
    for target in record.get("targets", [record.get("target", {})]):
        key = next((target[field] for field in ("result", "circuit", "implementation", "algorithm")
                    if field in target), None)
        declaration = target.get("declaration", source.get("declaration"))
        path = target.get("path", source.get("path"))
        statement = target.get("formal_statement", record.get("formalization", {}).get("statement"))
        scope = target.get("scope", record.get("scope", {}))
        if not (key and declaration and path and statement and scope):
            continue
        for run in reversed(record.get("runs", [])):
            outcome = run.get("outcomes", {}).get(key) if multiple else run
            if not outcome or "outcome" not in outcome:
                continue
            axioms = outcome.get("observed_axioms")
            if (outcome["outcome"] == "passed" and run.get("origin") in {"opentanuki", "independent"}
                    and axioms is not None and set(axioms) <= AXIOMS):
                yield revision, key, path, declaration, scope, {
                    "statement": statement, "axioms": sorted(axioms), "revision": revision,
                }
            break


class AuditCache:
    """Persist successful declarations and serialize access across release runs."""

    def __init__(self, path):
        self.path = Path(path)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        fd = os.open(self.path, os.O_CREAT | os.O_RDWR, 0o600)
        os.close(fd)
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute("""CREATE TABLE IF NOT EXISTS checks (
                fingerprint TEXT NOT NULL, declaration TEXT NOT NULL, receipt TEXT NOT NULL,
                PRIMARY KEY (fingerprint, declaration)
            )""")
            db.execute("""CREATE TABLE IF NOT EXISTS legacy_definition_checks (
                fingerprint TEXT NOT NULL, declaration TEXT NOT NULL, revision TEXT NOT NULL,
                run_digest TEXT NOT NULL, PRIMARY KEY (fingerprint, declaration)
            )""")

    def remember(self, receipts):
        with closing(sqlite3.connect(self.path)) as db, db:
            db.executemany("INSERT OR IGNORE INTO checks VALUES (?, ?, ?)", (
                (fingerprint, declaration, json.dumps(receipt, sort_keys=True))
                for fingerprint, declaration, receipt in receipts if fingerprint
            ))

    def find(self, fingerprints):
        found = {}
        with closing(sqlite3.connect(self.path)) as db, db:
            for declaration, fingerprint in fingerprints.items():
                if not fingerprint:
                    continue
                row = db.execute("SELECT receipt FROM checks WHERE fingerprint=? AND declaration=?",
                                 (fingerprint, declaration)).fetchone()
                if row:
                    receipt = json.loads(row[0])
                    if (receipt.get("statement") and REVISION.fullmatch(receipt.get("revision", ""))
                            and "axioms" in receipt and set(receipt["axioms"]) <= AXIOMS):
                        found[declaration] = receipt
        return found

    def checked_declarations(self):
        with closing(sqlite3.connect(self.path)) as db:
            rows = db.execute("SELECT declaration FROM checks UNION SELECT declaration FROM legacy_definition_checks")
            return {declaration for (declaration,) in rows}

    def remember_legacy_definitions(self, checks, revision, run_digest):
        """Import exact definition pins that passed a completed legacy run."""
        with closing(sqlite3.connect(self.path)) as db, db:
            db.executemany("INSERT OR IGNORE INTO legacy_definition_checks VALUES (?, ?, ?, ?)", (
                (fingerprint, declaration, revision, run_digest) for fingerprint, declaration in checks
            ))

    def find_legacy_definitions(self, fingerprints, required_statements):
        found = {}
        with closing(sqlite3.connect(self.path)) as db:
            for fingerprint, declaration, revision in db.execute(
                "SELECT fingerprint, declaration, revision FROM legacy_definition_checks"
            ):
                if (declaration not in required_statements and fingerprints.get(declaration) == fingerprint
                        and REVISION.fullmatch(revision)):
                    found[declaration] = {"revision": revision}
        return found
