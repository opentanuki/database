"""Private checkpoints for incremental catalogue validation. Never read one from a contribution.

A checkpoint describes the last catalogue that passed validation. It holds the content identity of every file, each
record as loaded with the warnings of its check, the circuit values that new circuits are compared with, and what
the check of each record read: record identifiers, passes over one kind of record, the open problems of a scope,
and files. A later run reloads and checks the files that changed together with every record whose check read
something that changed, and reuses the rest. A change to the schemas, the vocabulary, the scalar domains, or the
code that lint imports makes the next run a complete audit.
"""
import ast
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
from .checks import RecordIndex, require

# The version of check_batch in lint that this module works with.
PROTOCOL = 2
# Files that change the meaning of every record, so that a change to one of them calls for a complete audit.
GLOBAL = ("schemas/", "vocabulary/", "domains/")
TABLES = (
    "CREATE TABLE IF NOT EXISTS audit (rules TEXT, token TEXT, inventory TEXT, warnings TEXT)",
    "CREATE TABLE IF NOT EXISTS entries (key TEXT PRIMARY KEY, path TEXT, kind TEXT, data TEXT, notes TEXT)",
    "CREATE TABLE IF NOT EXISTS reads (item TEXT, reader TEXT, PRIMARY KEY (item, reader)) WITHOUT ROWID",
    "CREATE INDEX IF NOT EXISTS reads_by_reader ON reads(reader)",
    "CREATE TABLE IF NOT EXISTS evaluations (id TEXT PRIMARY KEY, map TEXT, data TEXT)",
    "CREATE INDEX IF NOT EXISTS evaluations_by_map ON evaluations(map)",
)
# Tables of the earlier append-only checkpoints, which a complete audit removes.
LEGACY = ("state", "records", "circuits")
# The identity stored for a file that changed while a run read the catalogue, which the next run then reloads.
UNSETTLED = "unsettled"


def closure(start="lint"):
    """The modules of this package that a module imports, directly or through one another, itself included.

    Imports inside functions count, because lint imports this module from inside its functions."""
    folder = Path(__file__).resolve().parent
    found, pending = set(), [start]
    while pending:
        name = pending.pop()
        path = folder / f"{name}.py"
        if name in found or not path.is_file():
            continue
        found.add(name)
        for node in ast.walk(ast.parse(path.read_bytes(), filename=str(path))):
            if isinstance(node, ast.ImportFrom):
                parts = node.module.split(".") if node.module else []
                if node.level == 1:
                    pending.extend(parts[:1] or [alias.name for alias in node.names])
                elif node.level == 0 and parts[:1] == ["tools"]:
                    pending.extend(parts[1:2] or [alias.name for alias in node.names])
            elif isinstance(node, ast.Import):
                pending.extend(alias.name.split(".")[1] for alias in node.names if alias.name.startswith("tools."))
    return sorted(found)


def rules():
    """A digest of everything that decides what a valid record is: the schemas, the versions of Python and of the
    libraries that read records, the source of every module that lint imports, and the vocabulary."""
    h = sha256(json.dumps([SCHEMAS, sys.version, *(version(p) for p in
                         ("PyYAML", "jsonschema", "referencing"))], sort_keys=True).encode())
    folder = Path(__file__).resolve().parent
    for p in [folder / f"{name}.py" for name in closure()] + [ROOT / "vocabulary/terms.yml"]:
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


def encode(item, root):
    """The text that stands for a record identifier or a read in the checkpoint, with files relative to the root."""
    if isinstance(item, tuple):
        if len(item) == 2 and item[0] in ("file", "claim") and Path(item[1]).is_relative_to(root):
            item = item[0], Path(item[1]).relative_to(root).as_posix()
        return json.dumps(list(item), default=repr)
    return json.dumps(item, default=repr)


def decode(text):
    item = json.loads(text)
    return tuple(item) if isinstance(item, list) else item


def chunks(items, size=500):
    items = list(items)
    for start in range(0, len(items), size):
        yield items[start:start + size]


@dataclass
class Batch:
    """The state of one validation run: the combined index of records, what this run loaded, and its findings.

    With a baseline, previous names the checkpoint, changes lists the relative paths that differ from it, and paths
    holds those that still exist. The records start as the baseline, notes holds the warnings of each record, reads
    holds what the check of each record loaded in this run read, and evicted holds the identifiers of baseline
    records that were dropped to be reloaded or because their files changed or went."""
    records: dict = field(default_factory=RecordIndex)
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
    changes: set = field(default_factory=set)
    notes: dict = field(default_factory=dict)
    reads: dict = field(default_factory=dict)
    evicted: set = field(default_factory=set)
    escalate: bool = False
    saved: bool = False

    def evict(self, paths):
        """Drop the baseline records stored at these paths, and return each as its kind, path and record."""
        gone = {}
        for key, (kind, path) in list(self.sources.items()):
            if path in paths and key not in self.added:
                gone[key] = kind, path, dict.pop(self.records, key)
                del self.sources[key]
                self.notes.pop(key, None)
                self.evicted.add(key)
        return gone

    def readers(self, items, root):
        """The identifiers of the baseline records whose last check read one of these items."""
        found = set()
        for part in chunks(sorted({encode(item, root) for item in items})):
            query = f"SELECT DISTINCT reader FROM reads WHERE item IN ({','.join('?' * len(part))})"
            found.update(decode(reader) for (reader,) in self.db.execute(query, part))
        return found

    def claims(self, keys, root):
        """The files that these baseline records claimed as attachments."""
        found = set()
        for part in chunks(sorted(encode(key, root) for key in keys)):
            query = f"SELECT item FROM reads WHERE reader IN ({','.join('?' * len(part))})"
            for (text,) in self.db.execute(query, part):
                item = decode(text)
                if isinstance(item, tuple) and len(item) == 2 and item[0] == "claim":
                    found.add(root / item[1])
        return found

    def unclaimed(self, paths, root):
        """The paths that no baseline record still in the index claims as an attachment."""
        result = []
        for path in paths:
            owners = self.db.execute("SELECT reader FROM reads WHERE item=?", (encode(("claim", str(path)), root),))
            if all(decode(owner) in self.evicted for (owner,) in owners):
                result.append(path)
        return result

    def peers(self, found):
        """The stored values of the unchanged circuits for the maps of the circuits found in this run."""
        if self.previous:
            for mid in sorted({row["map"] for row in found.values()}):
                for key, data in self.db.execute("SELECT id, data FROM evaluations WHERE map=? ORDER BY id", (mid,)):
                    if key not in self.added and key not in self.evicted:
                        yield key, decode_circuit(data)


def default_cache(root):
    if os.environ.get("TANUKI_VALIDATION_CACHE"):
        return Path(os.environ["TANUKI_VALIDATION_CACHE"])
    folder = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache"))
    return folder / "opentanuki" / (sha256(os.fsencode(root.resolve())).hexdigest() + ".sqlite3")


def baseline(db, batch, state):
    """Load the checkpoint into the batch as its baseline, unless a change since then calls for a complete audit."""
    root = batch.root
    old = json.loads(state[2])
    changes = {p for p in batch.files.keys() | old.keys() if batch.files.get(p) != old.get(p)}
    if any(p.startswith(GLOBAL) for p in changes):
        return
    batch.previous, batch.changes = state[1], changes
    batch.paths = {root / p for p in changes if p in batch.files}
    batch.warnings = json.loads(state[3])
    # Order the records as a complete audit loads them, path part by path part.
    for name, path, kind, data, notes in db.execute(
            "SELECT key, path, kind, data, notes FROM entries ORDER BY replace(path, '/', char(1))"):
        key = decode(name)
        batch.records[key] = json.loads(data)
        batch.sources[key] = (kind, root / path)
        if notes != "[]":
            batch.notes[key] = json.loads(notes)


def store(db, batch):
    """Write what this run validated into the checkpoint, replacing what it reloaded and what went."""
    root = batch.root
    if not batch.previous:
        for table in ("entries", "reads", "evaluations"):
            db.execute(f"DELETE FROM {table}")
        for table in LEGACY:
            db.execute(f"DROP TABLE IF EXISTS {table}")
    else:
        stale = [(encode(key, root),) for key in batch.evicted | batch.added]
        db.executemany("DELETE FROM entries WHERE key=?", stale)
        db.executemany("DELETE FROM reads WHERE reader=?", stale)
        db.executemany("DELETE FROM evaluations WHERE id=?",
                       [(key,) for key in batch.evicted | batch.added if isinstance(key, str)])
    entries, reads = [], []
    for key in batch.added:
        kind, path = batch.sources[key]
        name = encode(key, root)
        entries.append((name, path.relative_to(root).as_posix(), kind, json.dumps(batch.records[key]),
                        json.dumps(batch.notes.get(key, []))))
        reads.extend((encode(item, root), name) for item in batch.reads.get(key, ()) if item != key)
    db.executemany("INSERT INTO entries VALUES (?,?,?,?,?)", entries)
    db.executemany("INSERT OR IGNORE INTO reads VALUES (?,?)", reads)
    db.executemany("INSERT INTO evaluations VALUES (?,?,?)",
                   [(key, row["map"], encode_circuit(row)) for key, row in batch.evaluations.items()])
    db.execute("DELETE FROM audit")
    db.execute("INSERT INTO audit VALUES (?,?,?,?)",
               (batch.policy, batch.token, json.dumps(batch.files), json.dumps(batch.warnings)))


def settled(batch, files):
    """Mark every file that changed while the run read the catalogue, so that the next run reloads it.

    Such a file may have been read before or after its change. Its stored record is what the checks of this run saw,
    and the next run reloads the file and checks again every record that read it if its content differs."""
    moved = {p for p in batch.files.keys() | files.keys() if batch.files.get(p) != files.get(p)}
    if moved:
        batch.files = {**batch.files, **dict.fromkeys(moved, UNSETTLED)}
        batch.token = sha256(json.dumps([batch.policy, batch.files], sort_keys=True).encode()).hexdigest()


def validate(root, cache, *, full=False, strict=False, append_only=False):
    """Validate the catalogue against the checkpoint, which belongs to the trusted caller, and update it.

    The first run, a run with full, and a run after a change to the rules or to a global input audit everything;
    with append_only such a run fails instead. Any other run checks the files that changed since the checkpoint and
    the records whose checks read something that changed. A run that finds errors, or warnings under strict, leaves
    the checkpoint as it was, and so does a change to the rules during the run."""
    from . import lint

    root, cache = Path(root).resolve(), Path(cache).resolve()
    require(not cache.is_relative_to(root), "Keep the checkpoint outside the catalogue")
    if getattr(lint, "BATCH_PROTOCOL", None) != PROTOCOL:
        # lint came from a different version of the tools than this module: audit everything, store nothing.
        require(not append_only, "The validation tools changed while loading. Run the check again.")
        records, errors, warnings = lint.check_batch(root)
        return Batch(records=records, errors=errors, warnings=warnings, root=root)
    cache.parent.mkdir(parents=True, exist_ok=True)
    with closing(sqlite3.connect(cache, timeout=120)) as db, db:
        db.execute("BEGIN IMMEDIATE")
        for statement in TABLES:
            db.execute(statement)
        state = db.execute("SELECT rules, token, inventory, warnings FROM audit").fetchone()
        policy, files = rules(), inventory(root)
        token = sha256(json.dumps([policy, files], sort_keys=True).encode()).hexdigest()
        batch = Batch(cache=cache, root=root, policy=policy, files=files, token=token)
        if state and not full and state[0] == policy:
            baseline(db, batch, state)
        require(batch.previous or not append_only, "No compatible checkpoint for an incremental run. "
                                                   "Run an explicit audit.")
        if batch.previous == batch.token:
            return batch
        batch.db = db
        try:
            _, batch.errors, batch.warnings = lint.check_batch(root, batch=batch)
            if batch.escalate:
                require(not append_only, "A changed record takes the identifier or slug of an unchanged record. "
                                         "Run an explicit audit.")
                batch = Batch(cache=cache, root=root, policy=policy, files=files, token=token)
                _, batch.errors, batch.warnings = lint.check_batch(root, batch=batch)
        finally:
            batch.db = None
        if batch.errors or (strict and batch.warnings):
            return batch
        require(rules() == policy, "Sources changed during validation")
        settled(batch, inventory(root))
        store(db, batch)
        batch.saved = True
    return batch
