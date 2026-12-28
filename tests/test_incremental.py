"""An append may use old records as facts, never as fresh validation targets."""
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
        self.assertIn("Duplicate record", str(self.validate().errors))
        dup.unlink()
        self.add(tags=["unknown-tag"])
        self.assertTrue(self.validate(strict=True).warnings)
        self.add()
        self.assertEqual(self.validate().previous, self.token)

    def test_edit_delete_and_attachment_invalidate(self):
        f = self.root / "circuits/square/square.txt"
        f.write_text("invalid")
        with self.assertRaises(ValueError):
            self.validate(append_only=True)
        self.assertTrue(self.validate().errors)
        f.unlink()
        self.assertTrue(self.validate().errors)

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
        with self.assertRaises(ValueError):
            self.validate(append_only=True)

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
