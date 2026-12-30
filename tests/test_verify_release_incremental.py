"""Check that release verification redoes only the work that changed inputs require."""

import io
import os
from contextlib import redirect_stdout
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import yaml

from tools import verify_release
from tools.verify_release import Commit, RecordCache, persistent_worktree, records

GIT = shutil.which("git")
IDENTITY = {"GIT_AUTHOR_NAME": "Test", "GIT_AUTHOR_EMAIL": "test@example.com",
            "GIT_COMMITTER_NAME": "Test", "GIT_COMMITTER_EMAIL": "test@example.com"}


def run_git(root, *args):
    env = dict(os.environ, **IDENTITY)
    return subprocess.run(["git", "-C", str(root), *args], check=True, capture_output=True, env=env).stdout


def repository(root, files):
    root.mkdir(parents=True, exist_ok=True)
    run_git(root, "init", "-q", "-b", "main")
    for name, contents in files.items():
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text(contents)
    run_git(root, "add", "-A")
    run_git(root, "commit", "-q", "-m", "first")
    return run_git(root, "rev-parse", "HEAD").decode().strip()


def byte_comparison(commit):
    """The same commit with Git's snapshot disabled, so every answer compares bytes."""
    exact = Commit.__new__(Commit)
    exact.__dict__.update({k: v for k, v in commit.__dict__.items() if k not in ("worktree_changes", "sorted_paths")})
    exact.__dict__["worktree_changes"] = None
    return exact


class RecordParseCache(unittest.TestCase):
    def test_cached_records_match_parsing_and_only_changed_files_are_parsed(self):
        with tempfile.TemporaryDirectory() as tmp:
            root, cache_path = Path(tmp) / "catalogue", Path(tmp) / "private" / "records.sqlite3"
            files = {
                "results/R000001.yml": "id: R000001\nruns:\n  - date: 2026-12-29\n    value: 1.5\nflags: {7: yes}\n",
                "maps/M000001/map.yml": "id: M000001\nbase: &base [1, 2]\ncopy: *base\nname: 'x'\n",
                "kernels/K000001.yml": "id: K000001\nsource: {path: a.c, revision: null}\n",
                "notes/list.yml": "- not a record\n",
            }
            for name, text in files.items():
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text(text)
            plain = list(records(root))
            self.assertEqual([path.name for path, _, _ in plain], ["K000001.yml", "R000001.yml", "map.yml"])
            parsed = []
            original = verify_release.parse_yaml

            def counting(raw):
                parsed.append(raw)
                return original(raw)

            with patch("tools.verify_release.parse_yaml", side_effect=counting):
                cold = list(records(root, RecordCache(cache_path, root)))
                self.assertEqual(len(parsed), 4)
                warm = list(records(root, RecordCache(cache_path, root)))
                self.assertEqual(len(parsed), 4)
                (root / "kernels/K000001.yml").write_text("id: K000001\nsource: {path: b.c}\n")
                changed = list(records(root, RecordCache(cache_path, root)))
                self.assertEqual(len(parsed), 5)
            for result in (cold, warm):
                self.assertEqual(result, plain)
                self.assertEqual([type(row[2]["runs"][0]["date"]) for row in result if "runs" in row[2]],
                                 [type(plain[1][2]["runs"][0]["date"])])
            self.assertEqual(changed[0][2]["source"], {"path": "b.c"})
            warm_map = warm[2][2]
            self.assertIs(warm_map["base"], warm_map["copy"])
            (root / "results/R000001.yml").unlink()
            list(records(root, RecordCache(cache_path, root)))
            self.assertNotIn("results/R000001.yml", RecordCache(cache_path, root).load())

    def test_c_loader_matches_the_pure_loader(self):
        text = "id: R1\nwhen: 2026-01-02\nnumbers: [1, 2.0, .inf, 0x1F, 0o17]\nflag: on\nempty:\n"
        self.assertEqual(verify_release.parse_yaml(text), yaml.safe_load(text))
        with self.assertRaises(yaml.YAMLError):
            verify_release.parse_yaml("id: [unclosed\n")


@unittest.skipUnless(GIT, "Git is required")
class GitSnapshot(unittest.TestCase):
    def test_snapshot_answers_match_byte_comparison(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "kernels"
            files = {f"routines/{name}/{part}": f"{name} {part}\n"
                     for name in ("same", "edited", "extra", "ignored", "deleted", "linked", "added", "outside")
                     for part in ("scalar.c", "implementation.yml")}
            files["routines/same/body.inc"] = "body\n"
            files[".gitignore"] = "*.o\n"
            files["shared/outside.c"] = "shared\n"
            repository(root, files)
            os.symlink("scalar.c", root / "routines/linked/alias.c")
            run_git(root, "add", "-A")
            run_git(root, "commit", "-q", "-m", "link")
            (root / "routines/edited/scalar.c").write_text("changed\n")
            (root / "routines/extra/notes.txt").write_text("untracked\n")
            (root / "routines/ignored/scalar.o").write_text("ignored\n")
            (root / "routines/deleted/implementation.yml").unlink()
            (root / "routines/added/new.c").write_text("staged\n")
            run_git(root, "add", "routines/added/new.c")
            (root / "shared/outside.c").write_text("changed shared\n")
            commit = Commit(root.resolve(), "HEAD")
            exact = byte_comparison(commit)
            self.assertIsNotNone(commit.worktree_changes)
            sources = [{"path": f"routines/{name}/scalar.c", "manifest": f"routines/{name}/implementation.yml"}
                       for name in ("same", "edited", "extra", "ignored", "deleted", "linked", "added")]
            sources.append({"path": "shared/outside.c", "manifest": "routines/outside/implementation.yml"})
            answers = [commit.routine_unchanged(source) for source in sources]
            self.assertEqual(answers, [exact.routine_unchanged(source) for source in sources])
            self.assertEqual(answers, [True] + [False] * 7)
            folder, dependencies = commit.routine_files(sources[0])
            self.assertTrue(commit.confirmed(dependencies, folder))
            names = sorted(files) + ["routines/linked/alias.c", "missing.c"]
            self.assertEqual([commit.unchanged(name) for name in names], [exact.unchanged(name) for name in names])

    def test_line_ending_conversion_disables_the_snapshot(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            repository(root, {".gitattributes": "*.c text eol=lf\n", "a.c": "x\n"})
            (root / "a.c").write_bytes(b"x\r\n")
            commit = Commit(root.resolve(), "HEAD")
            self.assertIsNone(commit.worktree_changes)
            self.assertFalse(commit.unchanged("a.c"))


@unittest.skipUnless(GIT, "Git is required")
class PersistentWorktree(unittest.TestCase):
    def test_worktree_is_seeded_once_and_moved_between_commits(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            main = tmp / "proofs"
            first = repository(main, {"lean-toolchain": "v1\n", "lake-manifest.json": "{}\n",
                                      ".gitignore": "/.lake/\n", "Proofs.lean": "theorem a : True := trivial\n"})
            (main / ".lake/build/lib").mkdir(parents=True)
            (main / ".lake/build/lib/Proofs.olean").write_text("built")
            (tmp / "packages/dependency").mkdir(parents=True)
            (tmp / "packages/dependency/marker").write_text("dependency")
            (main / ".lake/packages").symlink_to(tmp / "packages")
            (main / "Proofs.lean").write_text("theorem b : True := trivial\n")
            run_git(main, "commit", "-q", "-am", "second")
            second = run_git(main, "rev-parse", "HEAD").decode().strip()
            parent = tmp / "release"
            output = io.StringIO()
            with redirect_stdout(output):
                with persistent_worktree(Commit(main.resolve(), first), parent) as checkout:
                    self.assertEqual((checkout / "Proofs.lean").read_text(), "theorem a : True := trivial\n")
                    self.assertEqual((checkout / ".lake/build/lib/Proofs.olean").read_text(), "built")
                    self.assertEqual((checkout / ".lake/packages/dependency/marker").read_text(), "dependency")
                    self.assertFalse((checkout / ".lake/packages").is_symlink())
                    (checkout / ".lake/build/lib/Proofs.olean").write_text("rebuilt in the worktree")
                (main / ".lake/build/lib/Later.olean").write_text("not copied again")
                with persistent_worktree(Commit(main.resolve(), second), parent) as again:
                    self.assertEqual(again, checkout)
                    self.assertEqual((again / "Proofs.lean").read_text(), "theorem b : True := trivial\n")
                    self.assertEqual((again / ".lake/build/lib/Proofs.olean").read_text(), "rebuilt in the worktree")
                    self.assertFalse((again / ".lake/build/lib/Later.olean").exists())
            self.assertEqual(output.getvalue().count("Seeding"), 1)
            self.assertEqual((main / ".lake/build/lib/Proofs.olean").read_text(), "built")
            self.assertIn(str(checkout), run_git(main, "worktree", "list").decode())
            (checkout / "stray.lean").write_text("theorem stray : True := trivial\n")
            with self.assertRaises(ValueError), redirect_stdout(io.StringIO()):
                with persistent_worktree(Commit(main.resolve(), second), parent):
                    pass
            self.assertTrue((checkout / "stray.lean").exists())
            self.assertTrue((checkout / ".lake/build/lib/Proofs.olean").exists())


if __name__ == "__main__":
    unittest.main()
