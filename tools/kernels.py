"""Check that the manifests of opentanuki/kernels and the kernel records agree.

Run python -m tools.kernels from the repository root, with a checkout of the
kernels repository beside this one or its path as the argument. Every manifest
kernels/<map>/<implementation>/implementation.yml must have an implementation
record, and each of its variants a kernel record, with the same identifiers,
links, paths, processor requirements, and coefficient types. Conversely, every
kernel record and every implementation whose source is the kernels repository
must belong to a manifest, unless the record is deprecated or merged and so
keeps its source at its pinned revision. With --stamp, each kernel record without a source
revision receives the commit checked out in the kernels repository, provided
that the commit holds the routine's source and manifest unchanged.
"""

import argparse
import re
import subprocess
import sys
from pathlib import Path

import yaml

from .catalogue import ROOT

REPOSITORY = "https://github.com/opentanuki/kernels"
DIRECTORIES = {"A": "algorithms", "I": "implementations", "K": "kernels", "P": "references"}


def load_records(root=ROOT):
    """Algorithm, implementation, kernel, and reference records keyed by identifier, with their files."""
    records, files = {}, {}
    for prefix, directory in DIRECTORIES.items():
        for path in sorted((Path(root) / directory).rglob("*.yml")):
            record = yaml.safe_load(path.read_text(encoding="utf-8"))
            if isinstance(record, dict) and str(record.get("id", "")).startswith(prefix):
                records[record["id"]] = record
                files[record["id"]] = path
    return records, files


def manifests(kernels):
    """Each manifest below kernels/ with its directory relative to the repository root."""
    for path in sorted((Path(kernels) / "kernels").glob("*/*/implementation.yml")):
        yield path.parent.relative_to(kernels).as_posix(), yaml.safe_load(path.read_text(encoding="utf-8"))


def repository_references(records):
    return {key for key, item in records.items() if key.startswith("P")
            and item.get("repository", {}).get("url", "").rstrip("/") == REPOSITORY}


def compare(records, kernels, *, entries=None, added=None):
    """Return every disagreement between the manifests and the records."""
    errors = []
    sources = repository_references(records)
    listed_implementations, listed_kernels = set(), set()
    for directory, manifest in (manifests(kernels) if entries is None else entries):
        where = f"{directory}/implementation.yml"
        iid = manifest["id"]
        if added is not None and iid not in added:
            errors.append(f"{where}: expected a new implementation, found {iid}")
        listed_implementations.add(iid)
        if manifest.get("placeholder_references"):
            errors.append(f"{where}: placeholder references")
        impl = records.get(iid)
        if impl is None:
            errors.append(f"{where}: no implementation record {iid}")
            continue
        source = impl.get("source", {})
        if source.get("reference") not in sources or source.get("path") != directory:
            errors.append(f"{iid}: source must be {directory} in the kernels repository")
        for field in ("algorithm", "circuit"):
            if impl.get(field) != manifest[field]:
                errors.append(f"{iid}: {field} {impl.get(field)} differs from {manifest[field]} in {where}")
        algorithm = records.get(impl["algorithm"], {})
        if algorithm.get("map") != manifest["map"]:
            errors.append(f"{iid}: the algorithm computes {algorithm.get('map')}, not {manifest['map']}")
        types = set(manifest["symbols"])
        if set(impl.get("data_types", types)) != types:
            errors.append(f"{iid}: data types differ from {where}")
        for backend, variant in manifest["variants"].items():
            kid = variant["kernel"]
            if added is not None and kid not in added:
                errors.append(f"{where}: expected a new kernel, found {kid}")
            listed_kernels.add(kid)
            kernel = records.get(kid)
            if kernel is None:
                errors.append(f"{where}: no kernel record {kid} for {backend}")
                continue
            expected = {
                "implementation": iid,
                "circuit": manifest["circuit"],
                "fallback circuit": manifest.get("fallback", {}).get("circuit"),
                "source path": f"{directory}/{variant['source']}",
                "manifest": where,
                "architecture": variant["architecture"],
                "instruction sets": sorted(variant["requires"]),
                "data types": sorted(types),
            }
            actual = {
                "implementation": kernel.get("implementation"),
                "circuit": kernel.get("circuit"),
                "fallback circuit": kernel.get("fallback", {}).get("circuit"),
                "source path": kernel.get("source", {}).get("path"),
                "manifest": kernel.get("source", {}).get("manifest", where),
                "architecture": kernel.get("architecture"),
                "instruction sets": sorted(kernel.get("instruction_sets", [])),
                "data types": sorted(kernel.get("data_types", [])),
            }
            for field, value in expected.items():
                if actual[field] != value:
                    errors.append(f"{kid}: {field} {actual[field]} differs from {value} in {where}")
    for key, item in sorted(records.items()):
        if added is not None and key not in added:
            continue
        # a withdrawn implementation or kernel keeps its record, whose source stays at its pinned revision
        if item.get("lifecycle", {}).get("status") in ("deprecated", "merged"):
            continue
        if key.startswith("K") and key not in listed_kernels:
            errors.append(f"{key}: no manifest lists this kernel")
        if (key.startswith("I") and item.get("source", {}).get("reference") in sources
                and key not in listed_implementations):
            errors.append(f"{key}: no manifest has this implementation")
    return errors


def git(kernels, *args):
    return subprocess.run(["git", *args], cwd=kernels, capture_output=True, text=True)


def check_revisions(records, kernels):
    """Each recorded revision must contain the source file of its kernel."""
    errors = []
    for key, item in sorted(records.items()):
        source = item.get("source", {}) if key.startswith("K") else {}
        if "revision" in source and git(kernels, "cat-file", "-e",
                                         f"{source['revision']}:{source['path']}").returncode:
            errors.append(f"{key}: revision {source['revision']} does not contain {source['path']}")
    return errors


def committed(kernels, paths):
    """The checked-out commit if it holds every path unchanged, or None."""
    head = git(kernels, "rev-parse", "HEAD")
    if head.returncode or git(kernels, "ls-files", "--error-unmatch", "--", *paths).returncode:
        return None
    if git(kernels, "diff", "--quiet", "HEAD", "--", *paths).returncode:
        return None
    return head.stdout.strip()


def stamp(records, files, kernels, commit=committed):
    """Add the checked-out commit to each kernel record without a revision and return the stamped IDs."""
    stamped = []
    for key, item in sorted(records.items()):
        source = item.get("source", {}) if key.startswith("K") else {}
        if not source or "revision" in source:
            continue
        revision = commit(kernels, [source["path"], source.get("manifest", source["path"])])
        if revision is None:
            continue
        path = files[key]
        text = path.read_text(encoding="utf-8")
        updated, count = re.subn(r"^source:\n", f"source:\n  revision: {revision}\n", text, flags=re.M)
        if count != 1:
            raise ValueError(f"{path}: expected one block mapping under source")
        path.write_text(updated, encoding="utf-8")
        source["revision"] = revision
        stamped.append(key)
    return stamped


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("kernels", nargs="?", type=Path, default=ROOT.parent / "kernels",
                        help="checkout of opentanuki/kernels, by default the directory kernels beside this one")
    parser.add_argument("--stamp", action="store_true",
                        help="add the checked-out commit to kernel records without a revision")
    args = parser.parse_args()
    if not (args.kernels / "kernels").is_dir():
        parser.error(f"{args.kernels} is not a checkout of opentanuki/kernels")
    records, files = load_records()
    if args.stamp:
        print(f"Stamped {len(stamp(records, files, args.kernels))} kernel records")
    errors = compare(records, args.kernels)
    if (args.kernels / ".git").exists():
        errors += check_revisions(records, args.kernels)
    for message in errors:
        print(f"error: {message}", file=sys.stderr)
    count = sum(1 for _ in manifests(args.kernels))
    print(f"{count} manifests, {len(errors)} disagreements")
    return int(bool(errors))


if __name__ == "__main__":
    sys.exit(main())
