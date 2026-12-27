from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tools.release_audit_cache import AuditCache, ProofInputs, imports, verification_checks
from tools.verify_release import declaration_citations, verify_declarations, verification


BASE_FILES = {
    "lean-toolchain": "leanprover/lean4:v4.35.0",
    "lake-manifest.json": json.dumps({"packages": [{"type": "git", "rev": "b" * 40}]}),
    "lakefile.toml": """
name = "test"
defaultTargets = ["Proofs"]
[[lean_lib]]
name = "Proofs"
srcDir = "lean"
globs = ["Proofs.*"]
moreLeanArgs = ["-DwarningAsError=true"]
""",
    "lean/Proofs/Main.lean": "import Proofs.Helper\ntheorem answer : True := True.intro\n",
    "lean/Proofs/Helper.lean": "import Proofs.Base\ndef helper := Base.value\n",
    "lean/Proofs/Base.lean": "def Base.value := 1\n",
    "lean/Proofs/Other.lean": "theorem other : True := True.intro\n",
}


def commit_from(root, revision, files):
    contents = {name: value.encode() for name, value in files.items()}
    blobs = {name: hashlib.sha1(raw).hexdigest() for name, raw in contents.items()}
    objects = {blobs[name]: raw for name, raw in contents.items()}
    return SimpleNamespace(root=root, revision=revision, blobs=blobs), objects


class Fingerprints(unittest.TestCase):
    def fingerprint(self, changed=None, revision="a"):
        files = dict(BASE_FILES, **(changed or {}))
        commit, objects = commit_from(Path("."), revision * 40, files)
        return ProofInputs(commit.revision, commit.blobs, objects.__getitem__).fingerprint("lean/Proofs/Main.lean")

    def test_nested_comments_and_multiline_headers(self):
        source = """  /- a note /- nested -/ -/
module
prelude
public /- intervening note -/ meta import
  Proofs.Helper
import all Proofs.Other -- inline
theorem a : True := True.intro
/- import Irrelevant.Module -/
"""
        self.assertEqual(list(imports(source)), ["Proofs.Helper", "Proofs.Other"])

    def test_imported_declaration_uses_its_own_source_path(self):
        citation = {"reference": "P000500", "path": "lean/Proofs/Main.lean", "declarations": [
            {"name": "Proofs.Main.answer"},
            {"name": "Proofs.Helper.helper", "path": "lean/Proofs/Helper.lean"},
        ]}
        entries = list(declaration_citations(citation))
        self.assertEqual([(item["declaration"], item["path"]) for item in entries], [
            ("Proofs.Main.answer", "lean/Proofs/Main.lean"),
            ("Proofs.Helper.helper", "lean/Proofs/Helper.lean"),
        ])

    def test_unrelated_changes_and_new_modules_reuse_the_same_fingerprint(self):
        config = BASE_FILES["lakefile.toml"].replace('"Proofs.*"', '"Proofs.*", "NewProofs.+"') + """
[[lean_lib]]
name = "Accuracy"
srcDir = "accuracy"
moreLeanArgs = ["-DwarningAsError=false"]
"""
        self.assertEqual(self.fingerprint(), self.fingerprint({
            "lean/Proofs/Other.lean": "theorem other : True := by trivial\n",
            "lean/NewProofs/Added.lean": "import Proofs.Base",
            "lakefile.toml": config,
        }, revision="c"))

    def test_transitive_source_package_and_build_changes_invalidate(self):
        for changes in [
            {"lean/Proofs/Base.lean": "def Base.value := 2"},
            {"lean/Proofs/Helper.lean": "import Proofs.Base\ndef helper := 3"},
            {"lean-toolchain": "leanprover/lean4:v4.36.0"},
            {"lake-manifest.json": json.dumps({"packages": [{"type": "git", "rev": "c" * 40}]})},
            {"lakefile.toml": BASE_FILES["lakefile.toml"].replace("true", "false")},
            {"lakefile.toml": BASE_FILES["lakefile.toml"].replace('"Proofs.*"', '"Other.*"')},
        ]:
            with self.subTest(changes=changes):
                self.assertNotEqual(self.fingerprint(), self.fingerprint(changes, revision="c"))

    def test_unreflected_inputs_are_conservative(self):
        changes = {"lean/Proofs/Helper.lean": 'def text := include_str "input.txt"\n'}
        self.assertIsNone(self.fingerprint(changes, "a"))
        self.assertIsNone(self.fingerprint({"lake-manifest.json": json.dumps({"packages": [{"type": "path"}]})}))


class IncrementalVerification(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.args = SimpleNamespace(audit_cache=self.root / "audit.sqlite3", worktree_parent=self.root,
                                    batch_size=32, timeout=60, recheck=False, reuse_copied_cache=None)
        self.receipt = {"statement": "theorem Proofs.Main.answer : True", "axioms": []}
        self.other_receipt = {"statement": "theorem Proofs.Other.other : True", "axioms": ["propext"]}
        self.main = {"reference": "P000500", "path": "lean/Proofs/Main.lean", "declaration": "Proofs.Main.answer"}
        self.other = {"reference": "P000500", "path": "lean/Proofs/Other.lean", "declaration": "Proofs.Other.other"}
        self.calls = []

    def verify(self, revision, files, proofs, records=(), stop=False, old_commits=None, key="R000001"):
        commit, objects = commit_from(self.root, revision, files)
        pending = {key: (None, None, None, proofs)}
        all_objects = dict(objects)
        for _, old_objects in (old_commits or {}).values():
            all_objects.update(old_objects)

        @contextmanager
        def blobs(root):
            yield all_objects.__getitem__

        @contextmanager
        def checkout(*args):
            yield self.root

        def audit(*args, checkpoint):
            requested = args[2]
            which = {self.main["declaration"]: self.receipt, self.other["declaration"]: self.other_receipt}
            self.calls.append(set(requested))
            for name in requested:
                checkpoint({name: which[name]})
                if stop:
                    raise KeyboardInterrupt

        with (patch("tools.verify_release.git_blobs", side_effect=blobs),
              patch("tools.verify_release.Commit", side_effect=lambda _, rev: old_commits[rev][0]),
              patch("tools.verify_release.audit", side_effect=audit),
              patch("tools.verify_release.check_pinned_packages"),
              patch("tools.verify_release.lean_worktree", side_effect=checkout)):
            return verify_declarations(self.args, commit, Path("wrapper"), pending, dict(enumerate(records)), set())

    def test_only_new_or_changed_proofs_are_built(self):
        self.verify("a" * 40, BASE_FILES, [self.main])
        self.verify("a" * 40, BASE_FILES, [self.main])
        changed = dict(BASE_FILES, **{"lean/Proofs/Unrelated.lean": "theorem added : True := True.intro"})
        self.verify("c" * 40, changed, [self.main, self.other])
        changed["lean/Proofs/Base.lean"] = "def Base.value := 2"
        self.verify("d" * 40, changed, [self.main, self.other])
        self.assertEqual(self.calls, [
            {self.main["declaration"]}, {self.other["declaration"]}, {self.main["declaration"]},
        ])

    def test_restart_reuses_completed_receipts_from_an_interrupted_batch(self):
        with self.assertRaises(KeyboardInterrupt):
            self.verify("a" * 40, BASE_FILES, [self.main, self.other], stop=True)
        self.verify("a" * 40, BASE_FILES, [self.main, self.other])
        self.assertEqual(self.calls, [
            {self.main["declaration"], self.other["declaration"]}, {self.other["declaration"]},
        ])

    def test_existing_verification_seeds_cross_commit_reuse(self):
        older = "a" * 40
        prior = verification("V000009", older, "4.35.0", [
            ({"result": "R000001", "path": self.main["path"], "declaration": self.main["declaration"],
              "formal_statement": self.receipt["statement"],
              "scope": {"coverage": "full", "statement": "True", "correspondence": "The theorem asserts True."}},
             {"outcome": "passed", "observed_axioms": []}),
        ])
        self.assertEqual(len(list(verification_checks(prior))), 1)
        observed, _version = self.verify("c" * 40, BASE_FILES, [dict(self.main, revision=older)], [prior],
                                        old_commits={older: commit_from(self.root, older, BASE_FILES)})
        self.assertEqual(self.calls, [])
        self.assertEqual(observed[self.main["declaration"]]["revision"], older)
        self.assertEqual(observed[self.main["declaration"]]["equivalent_revisions"], {older})

    def test_recheck_explicitly_replays(self):
        self.verify("a" * 40, BASE_FILES, [self.main])
        self.args.recheck = True
        self.verify("a" * 40, BASE_FILES, [self.main])
        self.assertEqual(self.calls, [{self.main["declaration"]}] * 2)

    def test_legacy_definition_passes_do_not_supply_missing_printed_statements(self):
        old = "a" * 40
        commit, objects = commit_from(self.root, old, BASE_FILES)
        inputs = ProofInputs(old, commit.blobs, objects.__getitem__)
        fingerprint = inputs.fingerprint(self.main["path"])
        declaration = self.main["declaration"]
        cache = AuditCache(self.args.audit_cache)
        cache.remember_legacy_definitions([(fingerprint, declaration)], old, "b" * 64)

        observed, _ = self.verify("c" * 40, BASE_FILES, [self.main], key="M000001")
        self.assertEqual(observed, {declaration: {"revision": old}})
        self.assertEqual(self.calls, [])
        observed, _ = self.verify("c" * 40, BASE_FILES, [self.main])
        self.assertEqual(observed[declaration]["statement"], self.receipt["statement"])
        self.assertEqual(self.calls, [{declaration}])


class VerificationRecordReuse(unittest.TestCase):
    def test_kernel_pin_only_moves_when_the_routine_changes(self):
        from tools.verify_release import Commit, main
        import yaml

        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "journals").mkdir()
            path = root / "kernels" / "K000001.yml"
            path.parent.mkdir()
            old = "a" * 40
            current = "b" * 40
            source = {"path": "routines/kernel.c", "manifest": "routines/implementation.yml", "revision": old}
            row = {"id": "K000001", "source": source}
            raw = yaml.safe_dump(row)
            native = Commit.__new__(Commit)
            native.root, native.revision = root, current
            native.blobs = {source["path"]: "code", source["manifest"]: "manifest", "routines/body.inc": "body"}
            native.routine_unchanged = lambda _source: True
            previous = Commit.__new__(Commit)
            previous.root, previous.revision = root, old
            for content, expected in (("body", old), ("different", current)):
                path.write_text(raw)
                previous.blobs = dict(native.blobs, **{"routines/body.inc": content})
                previous.__dict__.pop("sorted_paths", None)
                commits = {old: previous, current: native}
                with (self.subTest(content=content),
                      patch("tools.verify_release.Commit", side_effect=lambda _, rev: commits[rev]),
                      patch("tools.verify_release.records", return_value=[(path, raw, row)])):
                    self.assertEqual(main([
                        "--database", str(root), "--lean", str(root), "--kernels", str(root),
                        "--lean-commit", current, "--kernels-commit", current, "--capped-build", "/fake",
                        "--journals", str(root / "journals"), "--audit-cache", str(root / "cache.sqlite3"),
                    ]), 0)
                    self.assertEqual(yaml.safe_load(path.read_text())["source"]["revision"], expected)

    def test_completed_target_keeps_its_original_pin_and_verification(self):
        from tools.verify_release import main, scope
        import yaml

        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "journals").mkdir()
            revision = "a" * 40
            declaration = "Proofs.Main.answer"
            source = {"reference": "P000500", "path": "lean/Proofs/Main.lean",
                      "declaration": declaration, "revision": revision}
            row = {
                "id": "R000001", "map": "M000001", "relation": "upper-bound",
                "model": {"id": "MOD000004", "version": 1}, "measure": {"id": "MEAS000003", "version": 1},
                "statement": "One operation suffices.",
                "evidence": [{"role": "formalization", "citation": source}],
            }
            proof = {"statement": "theorem Proofs.Main.answer : True", "axioms": [], "revision": revision,
                     "equivalent_revisions": {revision}}
            coverage = scope(row, source, proof["statement"], {}, {})
            existing = verification("V000009", revision, "4.35.0", [(
                {"result": row["id"], "path": source["path"], "declaration": declaration,
                 "formal_statement": proof["statement"], "scope": coverage},
                {"outcome": "passed", "observed_axioms": []},
            )])
            raw = yaml.safe_dump(row)
            result, check = root / "R000001.yml", root / "V000009.yml"
            result.write_text(raw)
            rows = [(result, raw, row), (check, yaml.safe_dump(existing), existing)]
            for selected in (revision, "b" * 40):
                with (self.subTest(selected=selected),
                      patch("tools.verify_release.Commit", return_value=SimpleNamespace(
                            revision=selected, unchanged=lambda _path: True)),
                      patch("tools.verify_release.records", return_value=rows),
                      patch("tools.verify_release.verify_declarations", return_value=({declaration: proof}, "4.35.0")),
                      patch("tools.verify_release.allocate_verification") as allocate):
                    self.assertEqual(main([
                        "--database", str(root), "--lean", str(root), "--kernels", str(root),
                        "--lean-commit", selected, "--kernels-commit", selected, "--capped-build", "/fake",
                        "--journals", str(root / "journals"), "--audit-cache", str(root / "cache.sqlite3"),
                    ]), 0)
                    allocate.assert_not_called()
                    self.assertEqual(result.read_text(), raw)
