"""The release verifier records full coverage for a theorem stated exactly as the record's canonical statement."""

from pathlib import Path
import unittest

import yaml

from tools import statements, verify_release

ROOT = Path(__file__).resolve().parents[1]


def load(path):
    return yaml.safe_load((ROOT / path).read_text(encoding="utf-8"))


class CanonicalCoverage(unittest.TestCase):
    def setUp(self):
        mapping = next(load(p.relative_to(ROOT)) for p in (ROOT / "maps").glob("*/map.yml")
                       if load(p.relative_to(ROOT)).get("slug") == "matrix-multiplication")
        self.record = {"id": "R999990", "map": mapping["id"], "parameters": {"m": 3, "n": 3, "p": 4},
                       "domain": "D000012", "model": {"id": "MOD000001", "version": 1},
                       "measure": {"id": "MEAS000001", "version": 1}, "relation": "upper-bound", "value": 29,
                       "statement": "Over every field of characteristic 0, the tensor rank of <3,3,4> is at most 29."}
        self.by_id = {mapping["id"]: mapping, self.record["id"]: self.record}
        header = statements.expected(statements.claim(self.record, mapping),
                                     verify_release._Maps(self.by_id)).header
        self.module = f"import Catalogue.MatrixAlgebras\n\nnamespace MatrixAlgebras.R999990\n\n{header}\n  exact h\n"
        self.citation = {"reference": "P000500", "path": "results/MatrixAlgebras/R999990/Main.lean",
                         "declaration": "MatrixAlgebras.R999990.main"}
        self.saved = verify_release.LEAN_SOURCE
        self.addCleanup(setattr, verify_release, "LEAN_SOURCE", self.saved)

    def scope(self, source):
        verify_release.LEAN_SOURCE = lambda path: source if path == self.citation["path"] else None
        return verify_release.canonical_scope(self.record, self.citation, self.by_id)

    def test_exact_header_is_full_coverage(self):
        coverage = self.scope(self.module)
        self.assertEqual(coverage["coverage"], "full")
        self.assertIn("≤ 29", coverage["correspondence"])

    def test_any_difference_leaves_the_decision_to_other_rules(self):
        self.assertIsNone(self.scope(self.module.replace("≤ 29", "≤ 30")))
        self.assertIsNone(self.scope(None))
        other = dict(self.citation, path="results/MatrixAlgebras/R999991/Main.lean",
                     declaration="MatrixAlgebras.R999991.main")
        verify_release.LEAN_SOURCE = lambda path: self.module
        self.assertIsNone(verify_release.canonical_scope(self.record, other, self.by_id))


if __name__ == "__main__":
    unittest.main()
