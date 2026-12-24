"""Copy the Lean definitions of objects and maps from the formalization into their records.

The formalization lists its definitions in `definitions/catalogue.yml`, one entry per record:
`{record: O000004, module: Catalogue.Quaternions, declarations: [Catalogue.Quaternions, ...]}`.
For each entry this tool finds every declaration in the module's file, or else in another module of
the library (a record may show the definition it is built from), takes its source text from its
docstring to the end of its body, and writes the `formalization` field of the record. With
`--revision`, the files are read from that commit; without it, from the working tree, for previews.
With `--check`, it writes nothing and reports records whose stored source differs from the files.

    python3 -m tools.lean_definitions --repo ../machine-proofs [--revision SHA] [--check] [--part NAME ...]

With `--part`, only the named parts of the index under `definitions/catalogue/` are read (by file
stem), so that one finished part can be copied while others are still being written.
"""
import argparse
import re
import subprocess
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]
MODIFIERS = r"(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|private|protected|partial|unsafe|scoped|nonrec)\s+)*"
KEYWORDS = r"(?:def|abbrev|theorem|lemma|structure|class|instance|inductive|opaque|irreducible_def)"
HEADER = re.compile(rf"^{MODIFIERS}{KEYWORDS}\s+(?:\([^)]*\)\s*)?([^\s:(\[{{]+)")
# a line at column 0 that continues a declaration rather than starting a new command
ATTRIBUTES = re.compile(r"^(?:@\[[^\]]*\]\s*)+$")
ANONYMOUS = re.compile(rf"^{MODIFIERS}instance\s*(?:\([^)]*\)\s*|\[[^\]]*\]\s*|\{{[^}}]*\}}\s*)*:\s*([A-Za-z_][\w.]*)\s*\(?\s*([A-Za-z_][\w.]*)?")
CONTINUATION = re.compile(r"^(\||deriving|where|\)|\]|\}|termination_by|decreasing_by)")


def read(repo, revision, path):
    if revision:
        return subprocess.run(["git", "-C", str(repo), "show", f"{revision}:{path}"], check=True,
                              capture_output=True, text=True).stdout
    return (repo / path).read_text(encoding="utf-8")


def declarations(text):
    """Every top-level declaration of a Lean file, by full name, as (first line, last line, source)."""
    lines = text.split("\n")
    found, spaces, i = {}, [], 0
    while i < len(lines):
        line = lines[i]
        m = re.match(r"^namespace\s+(\S+)", line)
        if m:
            spaces.append(m.group(1)); i += 1; continue
        m = re.match(r"^end\s+(\S+)", line)
        if m and spaces and spaces[-1] == m.group(1):
            spaces.pop(); i += 1; continue
        start = i
        # a docstring and attributes directly above the header belong to the declaration
        if line.startswith("/--"):
            while i < len(lines) and "-/" not in lines[i]:
                i += 1
            i += 1
            while i < len(lines) and ATTRIBUTES.match(lines[i]):
                i += 1
            if i >= len(lines):
                break
        m = HEADER.match(lines[i])
        names = [m.group(1)] if m else []
        if not m:
            m = ANONYMOUS.match(lines[i])
            if not m:
                i = max(i, start) + 1
                continue
            # Lean names an anonymous instance after its class, and after the head of its first
            # argument unless that is the current namespace: register both candidates
            cls, arg = m.group(1).split(".")[-1], (m.group(2) or "").split(".")[-1]
            names = [f"inst{cls}"] + ([f"inst{cls}{arg}"] if arg else [])
        end = i + 1
        while end < len(lines) and (not lines[end] or lines[end][0] in " \t" or CONTINUATION.match(lines[end])):
            end += 1
        while end > i + 1 and not lines[end - 1].strip():
            end -= 1
        for name in names:
            full = name.removeprefix("_root_.") if name.startswith("_root_.") else ".".join([*spaces, name])
            found[full] = (start + 1, end, "\n".join(lines[start:end]))
        i = end
    return found




def block(entry):
    """The YAML text of a formalization field, with each source as a literal block."""
    out = ["formalization:", f"  reference: {entry['reference']}"]
    if entry.get("revision"):
        out.append(f"  revision: {entry['revision']}")
    out += [f"  module: {entry['module']}", f"  path: {entry['path']}", "  declarations:"]
    for d in entry["declarations"]:
        out.append(f"    - name: {d['name']}")
        if d.get("path"):
            out += [f"      module: {d['module']}", f"      path: {d['path']}"]
        out += [f"      lines: [{d['lines'][0]}, {d['lines'][1]}]", "      source: |-"]
        out += [("        " + s) if s else "" for s in d["source"].split("\n")]
    return "\n".join(out) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--repo", type=Path, required=True)
    ap.add_argument("--revision")
    ap.add_argument("--reference", default="P000500")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--part", action="append", help="read only this part of the index (repeatable)")
    args = ap.parse_args()

    records = {}
    for kind in ("objects/*/object.yml", "maps/*/map.yml"):
        for f in ROOT.glob(kind):
            m = re.search(r"^id: (\S+)", f.read_text(encoding="utf-8"), re.M)
            records[m.group(1)] = f
    # the main index and the parts that agents write while they work, under definitions/catalogue/
    if args.revision:
        listing = subprocess.run(["git", "-C", str(args.repo), "ls-tree", "--name-only", args.revision, "definitions/catalogue/"],
                                 capture_output=True, text=True).stdout.split()
    else:
        listing = [str(f.relative_to(args.repo)) for f in sorted((args.repo / "definitions/catalogue").glob("*.yml"))]
    if args.part:
        listing = [name for name in listing if Path(name).stem in args.part]
    index = []
    for name in ([] if args.part else ["definitions/catalogue.yml"]) + listing:
        try:
            index += yaml.safe_load(read(args.repo, args.revision, name)) or []
        except (FileNotFoundError, subprocess.CalledProcessError):
            pass
    cache, problems, written = {}, [], 0
    # the catalogue's definitions, and the underlying library, whose standard tensors records may show
    roots = ["definitions/Catalogue/", "lean/OpenTanuki/"]
    if args.revision:
        sources = subprocess.run(["git", "-C", str(args.repo), "ls-tree", "-r", "--name-only", args.revision, *roots],
                                 capture_output=True, text=True).stdout.split()
    else:
        sources = [str(f.relative_to(args.repo)) for r in roots for f in sorted((args.repo / r).rglob("*.lean"))]
    sources = [f for f in sources if f.endswith(".lean") and "/Tests/" not in f]
    library = None  # every declaration of the library, by name, read only when a record needs one

    def lookup(path, name):
        nonlocal library
        if path not in cache:
            cache[path] = declarations(read(args.repo, args.revision, path))
        if name in cache[path]:
            return path, cache[path][name]
        if library is None:
            library = {}
            for f in sources:
                if f not in cache:
                    cache[f] = declarations(read(args.repo, args.revision, f))
                for n in cache[f]:
                    library.setdefault(n, f)
        if name in library:
            return library[name], cache[library[name]][name]
        return None, None

    for item in index:
        rid, module = item["record"], item["module"]
        path = "definitions/" + module.replace(".", "/") + ".lean"
        decls = []
        for name in item["declarations"]:
            where, found = lookup(path, name)
            if not found:
                problems.append(f"{rid}: {name} not found in {path} or elsewhere in the library")
                continue
            first, last, source = found
            d = {"name": name, "lines": [first, last], "source": source}
            if where != path:
                d |= {"module": where.split("/", 1)[1].removesuffix(".lean").replace("/", "."), "path": where}
            decls.append(d)
        if rid not in records:
            problems.append(f"{rid}: no such record")
            continue
        if not decls:
            continue
        entry = {"reference": args.reference, "revision": args.revision, "module": module, "path": path,
                 "declarations": decls}
        f = records[rid]
        text = f.read_text(encoding="utf-8")
        current = yaml.safe_load(text).get("formalization")
        if args.check:
            stored = [(d["name"], d.get("path"), d["source"]) for d in (current or {}).get("declarations", [])]
            if stored != [(d["name"], d.get("path"), d["source"]) for d in decls]:
                problems.append(f"{rid}: stored source differs from {path}")
            continue
        text = re.sub(r"^formalization:\n(?:(?:[ ].*)?\n)*", "", text, flags=re.M).rstrip("\n") + "\n"
        f.write_text(text + block(entry), encoding="utf-8")
        assert yaml.safe_load(f.read_text(encoding="utf-8"))["formalization"]["declarations"][0]["source"] == decls[0]["source"]
        written += 1
    missing = sorted(set(records) - {i["record"] for i in index})
    if args.part:
        missing = []
    print(f"{len(index)} index entries; {written} records written; {len(missing)} records without a Lean definition")
    for p in problems:
        print("problem:", p)
    sys.exit(1 if problems else 0)


if __name__ == "__main__":
    main()
