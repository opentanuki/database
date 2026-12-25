"""Question and theorem records, and the regions in which theorems decide a question."""

import json
import math
import tempfile
import unittest
from copy import deepcopy
from pathlib import Path

from tools.catalogue import ROOT
from tools.lint import lint, load
from tools.questions import proved_formally
from tools.regions import contains, meets, point, shape

LEAN = dict(reference="P000500", revision="a" * 40, path="lean/Additivity.lean", declaration="Additivity.main")


class Regions(unittest.TestCase):
    def test_corners_decide_ranges(self):
        small = [dict(expression="min(r, s)", relation="at-most", value=8)]
        self.assertTrue(contains(small, {"r": (8, 8), "s": (9, math.inf)}))
        self.assertFalse(contains(small, {"r": (9, 99), "s": (9, 99)}))
        quadrant = [dict(expression="min(r, s)", relation="at-least", value=2069)]
        self.assertTrue(meets(quadrant, {"r": (2069, math.inf), "s": (2069, math.inf)}))
        self.assertFalse(meets(quadrant, {"r": (2056, 2068), "s": (2069, math.inf)}))
        self.assertTrue(contains(quadrant, point({"r": 2069, "s": 5000})))
        cell = [dict(expression="r", relation="exactly", value=7), dict(expression="s", relation="exactly", value=7)]
        self.assertTrue(meets(cell, {"r": (1, 8), "s": (7, 7)}))
        self.assertFalse(contains(cell, {"r": (1, 8), "s": (7, 7)}))
        self.assertEqual([shape(small), shape(quadrant), shape(cell)], ["down", "up", "box"])
        self.assertIsNone(shape([*small, *quadrant]))
        self.assertTrue(contains([dict(expression="r + s", relation="at-most", value=17)], point({"r": 8, "s": 9})))


class Records(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.data = {path: load(ROOT / path) for path in (
            "models/MOD000001/v1.yml", "measures/MEAS000001/v1.yml", "references/P000003.yml",
            "references/P000500.yml", "domains/real-numbers/domain.yml", "domains/integers/domain.yml")}
        rank = dict(symbol=r"\operatorname{R}(T)", description="Rank of the first summand.", minimum=1)
        self.question = dict(
            id="QM000001", name="Additivity", slug="additivity", measure={"id": "MEAS000001", "version": 1},
            scalars="field", statement="Is rank additive?", coordinates=["r", "s"],
            variables={"r": rank, "s": dict(rank, description="Rank of the second summand."),
                       "t": dict(rank, description="Rank of the direct sum.")},
            upward_closure=dict(statement="Padding keeps a failure.", evidence=[dict(role="formalization",
                                                                                      citation=LEAN)]))
        self.holds = dict(id="T000001", question="QM000001", name="Small rank", statement="Small ranks add.",
                          verdict="holds", region=[dict(expression="min(r, s)", relation="at-most", value=2)],
                          evidence=[dict(role="formalization", citation=dict(LEAN))])
        self.fails = dict(id="T000002", question="QM000001", name="A pair", statement="Some pair fails.",
                          verdict="fails", domains=["D000001"],
                          region=[dict(expression="min(r, s)", relation="at-least", value=20)],
                          witness=dict(description="A pair.", bounds={"r": {"at_least": 10, "at_most": 20},
                                                                       "s": {"at_least": 12, "at_most": 20}}),
                          evidence=[dict(role="formalization", citation=dict(
                              reference="P000500", path="lean/Pair.lean", notes="One hypothesis remains."))])
        self.data["questions/additivity.yml"] = self.question
        self.data["theorems/T000001.yml"] = self.holds
        self.data["theorems/T000002.yml"] = self.fails

    def check(self, error=None):
        for path, item in self.data.items():
            dest = self.root / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(json.dumps(item), encoding="utf-8")
        records, errors, _ = lint(self.root)
        if error:
            self.assertIn(error, "\n".join(errors))
        else:
            self.assertEqual(errors, [])
        return records

    def test_valid(self):
        records = self.check()
        self.assertTrue(proved_formally(records["T000001"]))
        self.assertFalse(proved_formally(records["T000002"]))

    def test_regions(self):
        self.holds["region"] = [dict(expression="min(r, t)", relation="at-most", value=2)]
        self.check("which are not coordinates")
        self.holds["region"] = [dict(expression="r - s", relation="at-most", value=2)]
        self.check("is not built from coordinates")
        self.holds["region"] = [dict(expression="min(r, s)", relation="at-most", value=2),
                                dict(expression="r + s", relation="at-least", value=3)]
        self.check("Write a region")
        del self.holds["region"]
        self.check("'region' is a required property")

    def test_witness(self):
        self.fails["region"][0]["value"] = 21
        self.check("misses the upper corner")
        self.fails["region"][0]["value"] = 19
        self.check("reaches below the upper corner")
        self.fails["region"][0]["value"] = 20
        self.fails["witness"]["bounds"]["s"] = {"at_least": 21, "at_most": 20}
        self.check("Witness bounds for s are empty")
        del self.fails["witness"]["bounds"]["s"]
        self.check("no bounds for the coordinate s")
        self.holds["witness"] = deepcopy(self.fails["witness"])
        self.check("False schema does not allow")

    def test_formalizations_and_domains(self):
        del self.holds["evidence"][0]["citation"]["revision"]
        self.check("Cite a finished formalization")
        self.holds["evidence"][0]["citation"] = dict(reference="P000500", path="lean/Additivity.lean")
        self.check("needs notes")
        self.holds["evidence"][0]["citation"]["notes"] = "In progress."
        self.fails["domains"] = ["D000002"]
        self.check("outside the question's field")
        self.fails["domains"] = ["D000001"]
        self.question["coordinates"] = ["r", "u"]
        self.check("Coordinate u is not a declared variable")


if __name__ == "__main__":
    unittest.main()
