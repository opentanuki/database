"""Private checkpoints for append-only catalogue validation. Never read one from a contribution."""
from contextlib import closing
from dataclasses import dataclass, field
from fractions import Fraction
from hashlib import sha256
from importlib.metadata import version
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys

from . import circuits
from .catalogue import ROOT, SCHEMAS
from .checks import pin, require


def rules():
    h = sha256(json.dumps([SCHEMAS, sys.version, *(version(p) for p in
                         ("PyYAML", "jsonschema", "referencing"))], sort_keys=True).encode())
    for p in sorted((ROOT / "tools").glob("*.py")) + [ROOT / "vocabulary/terms.yml"]:
        h.update(p.name.encode())
        h.update(p.read_bytes())
    return h.hexdigest()


def git_inventory(root):
    """Reuse Git blob identities in a normal checkout, including staged additions.

    Ask Git about unstaged, deleted and untracked files too. Never treat ignored
    data, sparse entries, submodules or symlinks as a clean source tree.
    """
    def listed(*args):
        raw = subprocess.check_output(["git", "ls-files", "-z", *args], cwd=root)
        return (os.fsdecode(p) for p in raw.split(b"\0") if p)

    def included(name):
        return not any(p in {".git", ".venv", "__pycache__", "node_modules"}
                       for p in name.split("/")[:-1])

    rows = {}
    for line in listed("-v", "--stage"):
        meta, name = line.split("\t", 1)
        tag, mode, oid, stage = meta.split()
        if tag != "H" or mode not in ("100644", "100755") or stage != "0":
            return None
        if included(name):
            rows[name] = "git:" + oid
    # No --exclude-standard: an ignored YAML file is still a catalogue input.
    pending = []
    for name in listed("--modified", "--deleted", "--others"):
        if included(name):
            path = root / name
            if path.is_symlink() or path.is_dir() or any(c in name for c in ('"', "\n", "\r")):
                return None
            if not path.exists():
                rows.pop(name, None)
            else:
                pending.append(name)
    if pending:
        names = b"".join(os.fsencode(p) + b"\n" for p in pending)
        ids = subprocess.check_output(["git", "hash-object", "--no-filters", "--stdin-paths"],
                                      input=names, cwd=root).decode().splitlines()
        rows.update((p, "git:" + oid) for p, oid in zip(pending, ids, strict=True))
    return rows


def inventory(root):
    if (root / ".git").exists():
        tracked = git_inventory(root)
        if tracked is not None:
            return tracked

    # Include articles, circuit programs, generators and census tables, even with unusual extensions.
    result = {}
    for directory, dirs, files in os.walk(root, onerror=raise_io):
        dirs[:] = [d for d in dirs if d not in {".git", ".venv", "__pycache__", "node_modules"}]
        base = Path(directory)
        for name in dirs + files:
            path = base / name
            require(not path.is_symlink(), f"Symlink in incremental source tree: {path}")
        for name in files:
            if name == ".git":
                continue
            path = base / name
            result[path.relative_to(root).as_posix()] = sha256(path.read_bytes()).hexdigest()
    return result


def raise_io(error):
    raise error


def encode_circuit(row):
    # Rational evaluations are sparse polynomials. Interned algebraic root numbers
    # are process-local, so retain the defining root, not just its integer index.
    roots = {}

    def poly(p):
        for m in p:
            for i in m:
                if i >= circuits.SYMBOL_BASE:
                    c = circuits._DEFINITIONS[i]
                    require(c.value is None, "Expected a reduced algebraic coefficient")
                    roots[i] = f"constant {c.name} = {c}"
        return [(m, c.numerator, c.denominator) for m, c in p.items()]

    return json.dumps(dict(row, outputs=[[poly(p), poly(q)] for p, q in row["outputs"]],
                           domain=[poly(p) for p in row["domain"]], roots=roots))


def decode_circuit(raw):
    row = json.loads(raw)
    symbols = {int(i): circuits._algebraic(line, 1, {}).index for i, line in row.pop("roots").items()}

    def poly(terms):
        return {tuple(sorted(symbols.get(i, i) for i in m)): Fraction(n, d) for m, n, d in terms}

    return dict(row, outputs=[(poly(p), poly(q)) for p, q in row["outputs"]],
                domain=[poly(p) for p in row["domain"]])


@dataclass
class Batch:
    records: dict = field(default_factory=dict)
    sources: dict = field(default_factory=dict)
    added: set = field(default_factory=set)
    evaluations: dict = field(default_factory=dict)
    warnings: list = field(default_factory=list)
    errors: list = field(default_factory=list)
    previous: str = ""
    token: str = ""
    paths: set | None = None
    db: object = None
    cache: Path | None = None
    root: Path | None = None
    policy: str = ""
    files: dict = field(default_factory=dict)

    def appendable(self, before):
        """The baseline may only gain files, without changes to global interpretation."""
        return (all(self.files.get(p) == value for p, value in before.items())
                and not any(p.startswith(("schemas/", "tools/", "vocabulary/", "domains/"))
                            for p in self.files.keys() - before.keys()))

    def peers(self, found):
        if self.previous:
            for mid in {row["map"] for row in found.values()}:
                for key, data in self.db.execute("SELECT id, data FROM circuits WHERE map=?", (mid,)):
                    yield key, decode_circuit(data)


def default_cache(root):
    if os.environ.get("TANUKI_VALIDATION_CACHE"):
        return Path(os.environ["TANUKI_VALIDATION_CACHE"])
    folder = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache"))
    return folder / "opentanuki" / (sha256(os.fsencode(root.resolve())).hexdigest() + ".sqlite3")


def validate(root, cache, *, full=False, strict=False, append_only=False):
    """Bootstrap once, then check only additions. The SQLite file belongs to the trusted caller."""
    from . import lint

    root, cache = Path(root).resolve(), Path(cache).resolve()
    require(not cache.is_relative_to(root), "Keep the checkpoint outside the catalogue")
    cache.parent.mkdir(parents=True, exist_ok=True)
    batch = Batch(cache=cache)
    with closing(sqlite3.connect(cache, timeout=120)) as db, db:
        db.execute("BEGIN IMMEDIATE")
        db.execute("CREATE TABLE IF NOT EXISTS state (rules TEXT, token TEXT, inventory TEXT, warnings TEXT)")
        db.execute("CREATE TABLE IF NOT EXISTS records (path TEXT PRIMARY KEY, kind TEXT, data TEXT)")
        db.execute("CREATE TABLE IF NOT EXISTS circuits (id TEXT PRIMARY KEY, map TEXT, data TEXT)")
        db.execute("CREATE INDEX IF NOT EXISTS peers ON circuits(map)")
        state = db.execute("SELECT * FROM state").fetchone()
        policy, files = rules(), inventory(root)
        batch.root, batch.policy, batch.files = root, policy, files
        batch.token = sha256(json.dumps([policy, files], sort_keys=True).encode()).hexdigest()
        if state and not full and state[0] == policy:
            old = json.loads(state[2])
            added = files.keys() - old.keys()
            if batch.appendable(old):
                batch.previous = state[1]
                batch.paths = {root / p for p in added}
                batch.warnings = json.loads(state[3])
                for path, kind, data in db.execute("SELECT * FROM records ORDER BY path"):
                    row = json.loads(data)
                    key = pin(row) if kind in lint.VERSIONED else row["id"]
                    batch.records[key] = row
                    batch.sources[key] = (kind, root / path)
        require(batch.previous or not append_only, "No compatible append-only checkpoint. Run an explicit audit.")
        if batch.previous == batch.token:
            return batch
        batch.db = db
        _, batch.errors, batch.warnings = lint.check_batch(root, batch=batch)
        batch.db = None
        if batch.errors or (strict and batch.warnings):
            return batch
        require(rules() == policy and inventory(root) == files, "Sources changed during validation")
        if not batch.previous:
            db.execute("DELETE FROM records")
            db.execute("DELETE FROM circuits")
        for key in batch.added:
            kind, path = batch.sources[key]
            db.execute("INSERT INTO records VALUES (?,?,?)",
                       (path.relative_to(root).as_posix(), kind, json.dumps(batch.records[key])))
        for key, row in batch.evaluations.items():
            db.execute("INSERT INTO circuits VALUES (?,?,?)", (key, row["map"], encode_circuit(row)))
        db.execute("DELETE FROM state")
        db.execute("INSERT INTO state VALUES (?,?,?,?)",
                   (policy, batch.token, json.dumps(files), json.dumps(batch.warnings)))
    return batch
