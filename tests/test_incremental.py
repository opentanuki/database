"""A checkpoint run reports exactly what a complete audit reports, and checks only the records a change can affect."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tools import incremental, lint
from tests import test_lint


class Appending(unittest.TestCase):
    def setUp(self):
        fixture = test_lint.CatalogueGraph()
        fixture.setUp()
        self.addCleanup(fixture.doCleanups)
        self.data = fixture.data
        self.root = fixture.root
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.cache = Path(tmp.name) / "state.sqlite3"
        self.result = fixture.result
        fixture.obj.pop("specialized_assessments")
        fixture.square.pop("complexity_assessment")
        for path, row in self.data.items():
            self.put(path, row)
        original = self.validate()
        self.assertEqual(original.errors, [])
        self.assertFalse(original.previous)
        self.token = original.token

    def put(self, name, row):
        p = self.root / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps(row) if isinstance(row, dict) else row, encoding="utf-8")
        return p

    def add(self, key="R000002", **fields):
        row = dict(self.result, id=key, evidence=[dict(role="proof", derivation="By expansion.")])
        row.update(fields)
        return self.put("results/" + key + ".yml", row)

    def validate(self, **kw):
        return incremental.validate(self.root, self.cache, **kw)

    def matches_audit(self, batch=None, **kw):
        """Run against the checkpoint and require the errors and warnings of a complete audit, in the same order."""
        batch = batch or self.validate(**kw)
        records, errors, warnings = lint.check_batch(self.root)
        self.assertEqual(batch.errors, errors)
        self.assertEqual(batch.warnings, warnings)
        if not errors:
            self.assertEqual(batch.records, records)
        return batch

    def checked(self, **kw):
        """The identifiers that a checkpoint run checks, which must report what a complete audit reports."""
        with patch.object(lint, "check_record", wraps=lint.check_record) as check:
            batch = self.validate(**kw)
        self.matches_audit(batch)
        self.assertTrue(batch.previous)
        return batch, {x.args[1]["id"] for x in check.call_args_list}

    def test_only_added_claim_and_noop(self):
        self.add(dependencies=["R000001"])
        with patch.object(lint, "validate", wraps=lint.validate) as schema, \
             patch.object(lint, "check_record", wraps=lint.check_record) as links, \
             patch.object(lint, "circuit_program", side_effect=AssertionError):
            batch = self.validate(append_only=True)
            self.assertEqual(batch.errors, [])
            self.assertEqual(batch.added, {"R000002"})
            self.assertEqual(batch.previous, self.token)
            self.assertEqual(self.validate(append_only=True).added, set())
            self.assertEqual([x.args[1]["id"] for x in schema.call_args_list], ["R000002"])
            self.assertEqual([x.args[1]["id"] for x in links.call_args_list], ["R000002"])
        self.assertEqual(batch.records, lint.lint(self.root)[0])

    def test_rejected_batch_is_never_cached(self):
        self.add(map="M999999")
        self.assertTrue(self.validate().errors)
        self.add(dependencies=["R000003"])
        self.add("R000003", dependencies=["R000002"])
        cycle = self.validate()
        self.assertIn("Cycle", str(cycle.errors))
        self.assertEqual(cycle.previous, self.token)
        self.add()
        self.assertEqual(self.validate().added, {"R000002", "R000003"})

    def test_duplicates_and_strict_warnings(self):
        dup = self.put("results/duplicate.yml", self.result)
        self.assertIn("Duplicate record", str(self.matches_audit().errors))
        dup.unlink()
        self.add(tags=["unknown-tag"])
        self.assertTrue(self.validate(strict=True).warnings)
        self.add()
        self.assertEqual(self.validate().previous, self.token)

    def test_edit_delete_and_attachment_invalidate(self):
        f = self.root / "circuits/square/square.txt"
        f.write_text("invalid")
        batch, checked = self.checked(append_only=True)
        self.assertTrue(batch.errors)
        self.assertEqual(checked, {"C000001"})
        f.unlink()
        self.assertIn("Missing or unsafe file", str(self.checked()[0].errors))

    def test_new_circuit_compared_with_old_without_rechecking_it(self):
        row = dict(self.data["circuits/square/circuit.yml"], id="C000002", slug="other",
                   file="other.txt", evidence=test_lint.formalization("C000002"))
        self.put("circuits/other/circuit.yml", row)
        self.put("circuits/other/other.txt", test_lint.SQUARE)
        with patch.object(lint.circuits, "disagreements", wraps=lint.circuits.disagreements) as compare, \
             patch.object(lint, "check_record", wraps=lint.check_record) as check:
            batch = self.validate(append_only=True)
            self.assertEqual(batch.errors, [])
            self.assertEqual([x.args[1]["id"] for x in check.call_args_list], ["C000002"])
            self.assertGreaterEqual(compare.call_count, 2)

    def test_git_index_worktree_ignored_and_untracked(self):
        from subprocess import run

        def git(*args):
            run(["git", *args], cwd=self.root, check=True)

        git("init", "-q")
        self.put(".gitignore", "ignored.yml\n")
        git("add", ".")
        self.assertFalse(self.validate().errors)
        added = self.add()
        self.assertEqual(self.validate(append_only=True).added, {"R000002"})
        git("add", str(added))
        self.assertFalse(self.validate(append_only=True).added)
        ignored = self.put("ignored.yml", {})
        self.assertIn("Unrecognized data file", str(self.validate(append_only=True).errors))
        ignored.unlink()
        added.write_text("broken")
        self.assertIn("results/R000002.yml", str(self.matches_audit(append_only=True).errors))

    def test_policy_change_requires_audit(self):
        with patch.object(incremental, "rules", return_value="changed"):
            with self.assertRaises(ValueError):
                self.validate(append_only=True)

    def test_duplicate_slug_and_orphan(self):
        row = dict(self.data["algorithms/A000001.yml"], id="A000002")
        self.put("algorithms/A000002.yml", row)
        self.put("circuits/another/unclaimed.txt", "unexpected")
        errors = str(self.validate(append_only=True).errors)
        self.assertIn("Duplicate slug", errors)
        self.assertIn("unreferenced attachment", errors)

    def test_edit_add_and_delete_match_audit(self):
        self.put("results/R000001.yml", dict(self.result, statement="Seven products are enough."))
        self.add()
        (self.root / "benchmarks/B000001.yml").unlink()
        batch, checked = self.checked(append_only=True)
        self.assertEqual(batch.errors, [])
        # the verification of R000001 reads it; nothing reads the benchmark
        self.assertEqual(checked, {"R000001", "R000002", "V000001"})
        self.assertEqual(self.validate(append_only=True).added, set())

    def test_cross_record_errors_match_audit(self):
        def mutate(path, **fields):
            original = (self.root / path).read_text(encoding="utf-8")
            self.put(path, dict(json.loads(original), **fields))
            return lambda: self.put(path, original)

        def remove(path):
            original = (self.root / path).read_text(encoding="utf-8")
            (self.root / path).unlink()
            return lambda: self.put(path, original)

        model = "models/MOD000001/v1.yml"
        cases = [
            # an unchanged result cites a verification that is gone
            lambda: remove("verifications/V000001.yml"),
            # an unchanged circuit, implementation and result now belong to a different map
            lambda: mutate("algorithms/A000001.yml", map="M000001"),
            # an unchanged circuit uses an operation that its model no longer allows
            lambda: mutate(model, operations=["add", "subtract"]),
            # an unchanged map loses its program file
            lambda: remove("maps/quaternion-squaring/square.yml"),
        ]
        for case in cases:
            restore = case()
            batch, checked = self.checked()
            self.assertTrue(batch.errors)
            self.assertEqual(batch.previous, self.token)
            self.assertLess(len(checked), len(batch.records))
            restore()
            self.assertEqual(self.matches_audit().errors, [])

    def test_unchanged_result_gains_warning(self):
        problem = dict(self.data["problems/Q000001.yml"], id="Q000002", name="Another product count")
        self.put("problems/Q000002.yml", problem)
        batch, checked = self.checked()
        self.assertIn("results/R000001.yml — Review possible link to Q000002", str(batch.warnings))
        self.assertIn("R000001", checked)

    def test_changed_record_taking_an_unchanged_slug_matches_audit(self):
        # the new file sorts before the unchanged owner of the slug, so a complete audit blames the owner
        row = dict(self.data["algorithms/A000001.yml"], id="A000000")
        self.put("algorithms/A000000.yml", row)
        self.assertIn("algorithms/A000001.yml — Duplicate slug", str(self.matches_audit().errors))
        with self.assertRaises(ValueError):
            self.validate(append_only=True)

    def test_deleting_any_file_matches_audit(self):
        for name in sorted(self.data):
            original = (self.root / name).read_bytes()
            (self.root / name).unlink()
            with self.subTest(deleted=name):
                self.matches_audit()
            (self.root / name).write_bytes(original)
        self.assertEqual(self.matches_audit().errors, [])

    def test_global_inputs_require_audit(self):
        domain = self.data["domains/integers/domain.yml"]
        self.put("domains/integers/domain.yml", dict(domain, summary=domain["summary"] + " "))
        with self.assertRaises(ValueError):
            self.validate(append_only=True)
        self.assertFalse(self.matches_audit().previous)

    def test_file_changed_during_a_run_is_checked_again(self):
        self.add()
        original = lint.check_record

        def edit(*args, **kw):
            self.add(statement="Seven products are enough.")
            return original(*args, **kw)

        with patch.object(lint, "check_record", side_effect=edit):
            batch = self.validate()
        self.assertEqual(batch.errors, [])
        self.assertTrue(batch.saved)
        self.assertEqual(batch.files["results/R000002.yml"], incremental.UNSETTLED)
        later, checked = self.checked()
        self.assertEqual(checked, {"R000002"})
        self.assertEqual(later.records["R000002"]["statement"], "Seven products are enough.")

    def test_rules_follow_the_import_closure(self):
        names = set(incremental.closure())
        self.assertLessEqual({"lint", "incremental", "checks", "circuits", "catalogue", "equivalences"}, names)
        self.assertFalse(names & {"verify_release", "kernels", "census", "release_audit_cache", "publication"})
