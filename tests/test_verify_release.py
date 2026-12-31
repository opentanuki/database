import hashlib
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import yaml

from tools.catalogue import validate
from tools.verify_release import (
    Commit, audit_source, blocked, edit_revisions, journal_names, lean_worktree, parse_audit,
    preserve_verified_pins, scope, verification, write_atomic,
)


class ReleaseVerification(unittest.TestCase):
    def test_pinning_preserves_comments_and_flow_style(self):
        old = """# Keep the record comment.
evidence:
  - role: formalization
    citation:
      reference: P000500
      path: lean/Example.lean
source: {path: kernels/example.c, revision: prior}
"""
        revision = "a" * 40
        updated = edit_revisions(old, [(("evidence", 0, "citation"), revision), (("source",), revision)])
        parsed = yaml.safe_load(updated)
        self.assertEqual(parsed["evidence"][0]["citation"]["revision"], revision)
        self.assertEqual(parsed["source"]["revision"], revision)
        self.assertTrue(updated.startswith("# Keep the record comment."))
        self.assertIn("source: {path: kernels/example.c, revision: " + revision + "}", updated)

    def test_blob_match_includes_kernel_body_and_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            files = {"routine/scalar.c": b"source", "routine/implementation.yml": b"variants",
                     "routine/body.inc": b"body"}
            commit = Commit.__new__(Commit)
            commit.root, commit.algorithm, commit.blobs = root, "sha1", {}
            (root / "routine").mkdir()
            for name, contents in files.items():
                (root / name).write_bytes(contents)
                commit.blobs[name] = hashlib.sha1(f"blob {len(contents)}\0".encode() + contents).hexdigest()
            source = {"path": "routine/scalar.c", "manifest": "routine/implementation.yml"}
            self.assertTrue(commit.routine_unchanged(source))
            (root / "routine/body.inc").write_bytes(b"changed")
            self.assertFalse(commit.routine_unchanged(source))
            self.assertFalse(commit.unchanged("../outside"))

    def test_open_journal_blocks_its_ids_and_paths(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            state = {"status": "open", "operations": [{"op": "ids", "block": ["R000001"]},
                                                       {"op": "dir", "path": str(root / "data")}]}
            (root / "open.json").write_text(json.dumps(state))
            (root / "other.json").write_text(json.dumps({"status": "accepted", "ids": ["R000002"]}))
            names = journal_names(root)
            self.assertTrue(blocked(names, "R000001", root / "unrelated"))
            self.assertTrue(blocked(names, "R000002", root / "data/R000002.yml"))
            self.assertFalse(blocked(names, "R000002", root / "unrelated"))

    def test_missing_and_disallowed_axiom_output_is_excluded(self):
        statements = {"Proofs.first": "Proofs", "Proofs.second": "Proofs", "Proofs.third": "Proofs"}
        source, positions = audit_source(statements)
        self.assertEqual(source.count("import Proofs\n"), 1)
        examples = {
            ("Proofs.first", "statement"): "theorem Proofs.first : True",
            ("Proofs.first", "axioms"): "'Proofs.first' does not depend on any axioms",
            ("Proofs.second", "statement"): "theorem Proofs.second : False",
            ("Proofs.second", "axioms"): "'Proofs.second' depends on axioms: [sorryAx]",
            ("Proofs.third", "statement"): "theorem Proofs.third : True",
        }
        output = "\n".join(json.dumps({"severity": "information", "pos": {"line": line}, "data": examples[item]})
                           for line, item in positions.items() if item in examples)
        self.assertEqual(parse_audit(output, positions),
                         {"Proofs.first": {"statement": "theorem Proofs.first : True", "axioms": []}})

    def test_single_and_batched_records_validate(self):
        scope = {"coverage": "full", "statement": "True.", "correspondence": "The theorem asserts True."}
        entries = [(dict(result=f"R{n:06d}", path="lean/Proofs.lean", declaration=f"Proofs.t{n}",
                         formal_statement=f"theorem Proofs.t{n} : True", scope=scope),
                    {"outcome": "passed", "observed_axioms": []}) for n in range(1, 3)]
        for batch in [entries[:1], entries]:
            record = verification("V000009", "a" * 40, "4.35.0", batch)
            validate("verification", record)

    def test_atomic_write_does_not_overwrite_a_changed_record(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "record.yml"
            write_atomic(path, None, "first")
            with self.assertRaises(ValueError):
                write_atomic(path, "stale", "replacement")
            self.assertEqual(path.read_text(), "first")
            write_atomic(path, "first", "second")
            self.assertEqual(path.read_text(), "second")

    def test_worktree_cache_is_copied_and_removed(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            main = root / "main"
            (main / ".lake/build").mkdir(parents=True)
            (main / ".lake/build/module.olean").write_text("main")
            (main / "packages").mkdir()
            (main / ".lake/packages").symlink_to(main / "packages")
            (main / "packages/dependency").mkdir()
            (main / "packages/dependency/marker").write_text("dependency")
            for name in ("lean-toolchain", "lake-manifest.json"):
                (main / name).write_text(name)
            commit = SimpleNamespace(root=main, revision="a" * 40)
            operations = []

            def git(_root, *args):
                operations.append(args)
                if args[:2] == ("worktree", "add"):
                    detached = Path(args[3])
                    detached.mkdir()
                    for name in ("lean-toolchain", "lake-manifest.json"):
                        (detached / name).write_text(name)
                return b""

            with patch("tools.verify_release.git", side_effect=git):
                with lean_worktree(commit, root) as checkout:
                    copied = checkout / ".lake/build/module.olean"
                    self.assertEqual(copied.read_text(), "main")
                    copied.write_text("modified copy")
                    self.assertEqual((main / ".lake/build/module.olean").read_text(), "main")
                    self.assertEqual((checkout / ".lake/packages/dependency/marker").read_text(), "dependency")
            self.assertEqual(operations[0][:3], ("worktree", "add", "--detach"))
            self.assertEqual(operations[-1], ("worktree", "remove", "--force", str(checkout)))
            self.assertFalse(checkout.exists())

    def test_correctness_and_cost_do_not_establish_unchecked_constraints(self):
        model = {"id": "MOD000004", "version": 1}
        measure = {"id": "MEAS000003", "version": 1}
        result = {"id": "R000001", "map": "M000001", "model": model, "measure": measure,
                  "relation": "upper-bound", "value": 1, "statement": "One product suffices.",
                  "algorithms": ["A000001"]}
        records = {
            "M000001": {"formalization": {"declarations": [{"name": "Catalogue.product"}]}},
            "A000001": {"map": "M000001"},
            "C000001": {"algorithm": "A000001", "costs": [{"model": model, "measure": measure,
                                                         "relation": "exact", "value": 1}]},
        }
        citation = {"declaration": "Circuits.C000001.correct"}
        statement = "theorem Circuits.C000001.correct : program = Catalogue.product"
        self.assertEqual(scope(result, citation, statement, records, {})["coverage"], "full")
        result["constraints"] = [{"measure": {"id": "MEAS000004", "version": 1}, "value": 0}]
        self.assertEqual(scope(result, citation, statement, records, {})["coverage"], "partial")

    def test_previously_verified_pin_survives_incomplete_evidence(self):
        path = "results/Example.lean"
        declaration = "Example.main"
        older, newer = "a" * 40, "b" * 40
        route = ("evidence", 0, "citation")
        result = {
            "id": "R000001",
            "evidence": [{"role": "formalization", "citation": {
                "reference": "P000500", "revision": older, "path": path, "declaration": declaration,
            }}],
        }
        updates = [(route, newer)]
        checked = {("R000001", ("P000500", older, path, declaration))}
        self.assertEqual(preserve_verified_pins(result, updates, checked, {}, {}, {}), ([], 1))
        observed = {declaration: {"statement": "theorem Example.main : True"}}
        with patch("tools.verify_release.scope", return_value={"coverage": "partial"}):
            self.assertEqual(preserve_verified_pins(result, updates, checked, observed, {}, {}), ([], 1))
        with patch("tools.verify_release.scope", return_value={"coverage": "full"}):
            self.assertEqual(preserve_verified_pins(result, updates, checked, observed, {}, {}), (updates, 0))
        self.assertEqual(preserve_verified_pins(result, updates, set(), {}, {}, {}), (updates, 0))

    def test_allowed_axioms_reported_with_universe_levels(self):
        declaration = "MatrixAlgebras.R000320.main"
        signature = f"theorem {declaration} : True"
        axioms = f"'{declaration}' depends on axioms: [propext, Classical.choice.{{u}}, Quot.sound.{{u}}]"
        output = "\n".join(json.dumps({"severity": "information", "pos": {"line": i}, "data": message})
                           for i, message in enumerate((signature, axioms), 1))
        positions = {1: (declaration, "statement"), 2: (declaration, "axioms")}
        self.assertEqual(parse_audit(output, positions), {
            declaration: {"statement": signature, "axioms": ["Classical.choice", "Quot.sound", "propext"]},
        })
        self.assertFalse(parse_audit(output.replace("Quot.sound.{u}", "sorryAx.{u}"), positions))


class ImpliedAssumptions(unittest.TestCase):
    """A circuit's assumption counts as stated when the result's own domain or assumptions imply it."""

    def setUp(self):
        from tools.verify_release import implied_assumption
        self.implied = implied_assumption
        self.by_id = {
            "M1": {"id": "M1", "base_ring": "R"},
            "D2": {"id": "D2", "type": "finite-field", "characteristic": 2},
            "D0": {"id": "D0", "type": "field", "characteristic": 0},
        }

    def test_domain_fixes_domain_and_characteristic(self):
        record = {"map": "M1", "domain": "D2"}
        self.assertTrue(self.implied({"parameter": "R", "predicate": "equals-domain", "domain": "D2"}, record, self.by_id))
        self.assertTrue(self.implied({"parameter": "R", "predicate": "characteristic-equal", "value": 2}, record, self.by_id))
        self.assertFalse(self.implied({"parameter": "R", "predicate": "characteristic-equal", "value": 3}, record, self.by_id))
        # the domain says nothing about a parameter other than the base ring
        self.assertFalse(self.implied({"parameter": "S", "predicate": "equals-domain", "domain": "D2"}, record, self.by_id))

    def test_invertible_integers(self):
        self.assertTrue(self.implied({"parameter": "R", "predicate": "invertible", "value": 3},
                                     {"map": "M1", "domain": "D2"}, self.by_id))
        self.assertFalse(self.implied({"parameter": "R", "predicate": "invertible", "value": 2},
                                      {"map": "M1", "domain": "D2"}, self.by_id))
        self.assertTrue(self.implied({"parameter": "R", "predicate": "invertible", "value": 6},
                                     {"map": "M1", "domain": "D0"}, self.by_id))
        thirty = {"map": "M1", "assumptions": [{"parameter": "R", "predicate": "invertible", "value": 30}]}
        self.assertTrue(self.implied({"parameter": "R", "predicate": "invertible", "value": 3}, thirty, self.by_id))
        self.assertFalse(self.implied({"parameter": "R", "predicate": "invertible", "value": 7}, thirty, self.by_id))
        self.assertFalse(self.implied({"parameter": "R", "predicate": "invertible", "value": 3}, {"map": "M1"}, self.by_id))

