"""Integration tests use synthetic linked records in temporary catalogues."""

import json
import tempfile
import unittest
from copy import deepcopy
from pathlib import Path

from tools.assessments import COLORS, status_for
from tools.catalogue import ROOT
from tools.lint import lint, load


class CatalogueGraph(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.data = {}
        for path in ["maps/quaternion-multiplication/map.yml", "maps/quaternion-squaring/map.yml",
                     "objects/quaternions/object.yml", "domains/real-numbers/domain.yml",
                     "domains/integers/domain.yml", "references/P000002.yml",
                     "families/hypercomplex-algebras/family.yml", "families/cayley-dickson-algebras/family.yml"]:
            self.data[path] = load(ROOT / path)
        self.square = self.data["maps/quaternion-squaring/map.yml"]
        self.obj = self.data["objects/quaternions/object.yml"]
        self.code = load(ROOT / "maps/quaternion-squaring/square.yml")
        self.data["maps/quaternion-squaring/square.yml"] = self.code
        self.model = dict(id="MOD000001", version=1, name="Arithmetic", slug="arithmetic",
                          summary="Exact arithmetic.", definition="Count scalar operations.",
                          correctness="Compare coordinate polynomials.", arities=[1],
                          map_kinds=["polynomial"], polynomial_equalities=["formal"],
                          division_free=True, operations=["add", "multiply", "subtract"])
        model = {"id": "MOD000001", "version": 1}
        measure = {"id": "MEAS000001", "version": 1}
        self.measure = dict(measure, name="Products", slug="products", summary="Product count.",
                            definition="Count multiplication gates.", objective="minimize",
                            models=[model.copy()], costs={"multiply": 1}, aggregation="Sum.")
        self.data["models/MOD000001/v1.yml"] = self.model
        self.data["measures/MEAS000001/v1.yml"] = self.measure
        scope = dict(map="M000002", domain="D000001", model=model.copy(), measure=measure)
        self.problem = dict(deepcopy(scope), id="Q000001", name="Minimum product count", objective="exact-value")
        self.result = dict(scope, id="R000001", relation="upper-bound", value=7,
                           problems=[dict(problem="Q000001", role="upper-bound")],
                           statement="Seven products suffice.", status="established", review="accepted",
                           algorithms=["A000001"], evidence=[dict(role="verification", verification="V000001")])
        self.data["problems/Q000001.yml"] = self.problem
        self.data["results/R000001.yml"] = self.result
        self.review = dict(status="little-known", domain="D000001", date="2026-12-21",
                           justification="Only a direct construction is recorded.",
                           core_problems=["Q000001"], based_on=["R000001"])
        self.square["complexity_assessment"] = self.review
        self.obj["specialized_assessments"] = [deepcopy(self.review)]
        self.algorithm = dict(id="A000001", name="Square", slug="square", summary="Compute a square.",
                              map="M000002", definition=dict(type="formula", expression="q^2"),
                              evidence=[dict(role="proof", derivation="Expand the square.")],
                              featured_implementations=["I000001"])
        self.data["algorithms/A000001.yml"] = self.algorithm
        self.circuit = dict(id="C000001", name="Square", slug="square", algorithm="A000001",
                            model=model.copy(), file="code.yml")
        self.data["circuits/square/circuit.yml"] = self.circuit
        self.data["circuits/square/code.yml"] = deepcopy(self.code)
        self.impl = dict(id="I000001", name="Square", slug="square", algorithm="A000001",
                         summary="A coordinate formula.", language="Lean",
                         source={"reference": "P000002"}, circuit="C000001")
        self.data["implementations/I000001.yml"] = self.impl
        self.verification = dict(id="V000001", name="Identity", target={"result": "R000001"},
                                 method="exact-identity", source={"reference": "P000002", "path": "Example"},
                                 checker={"name": "Example", "version": "1"},
                                 replay={"commands": ["example"], "success": "Identity holds."},
                                 scope=dict(coverage="full", statement="Check all coordinates.",
                                            correspondence="Check the upper bound."))
        self.data["verifications/V000001.yml"] = self.verification
        self.run = dict(origin="independent", date="2026-12-21", workload=dict(mode="single",
                        distribution="Uniform.", sample_count=25), timing=dict(unit="ns", region="Call",
                        aggregation="Median"), measurements={"a": {"median": 3}, "b": {"median": 2}},
                        ratios=[dict(numerator="a", denominator="b", aggregation="ratio-of-medians", value=1.5)])
        self.bench = dict(id="B000001", name="Speed", map="M000002", domain="D000001",
                          comparison="matched", implementations={"a": {"id": "I000001"}, "b": {"id": "I000001"}},
                          environment=dict(cpu="Example", os="Linux", threads=1),
                          arithmetic=dict(input="double", intermediate="double", output="double"),
                          experiments={"single": self.run})
        self.data["benchmarks/B000001.yml"] = self.bench
        self.search = dict(date="2026-12-21", outcome="no-results", references=["P000002"],
                           links={"zbMATH Open": "https://zbmath.org/"})

    def check(self, error=None):
        for path, item in self.data.items():
            dest = self.root / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            if isinstance(item, bytes):
                dest.write_bytes(item)
            else:
                dest.write_text(json.dumps(item) if isinstance(item, dict) else item, encoding="utf-8")
        records, errors, warnings = lint(self.root)
        if error:
            self.assertIn(error, "\n".join(errors))
        else:
            self.assertEqual(errors, [])
            self.assertEqual(warnings, [])
        return records

    def test_repository(self):
        records, errors, _ = lint(ROOT)
        self.assertEqual(errors, [])
        self.assertIn("M000002", records)

    def test_page_status(self):
        index = self.check()
        self.assertEqual(status_for(self.obj, index), "unassessed")
        self.assertEqual(status_for(self.obj, index, domain="D000002"), "unassessed")
        self.assertEqual(status_for(index["M000001"], index), "unassessed")
        self.assertEqual(status_for(self.obj, index, domain="D000001"), "little-known")
        for status, color in [("little-known", "red"), ("significant-progress", "yellow"),
                              ("well-understood", "green")]:
            self.review["status"] = status
            self.assertEqual(COLORS[status_for(self.square, index)], color)
        self.assertEqual(COLORS["nothing-known"], "white")

    def test_wrong_assessments(self):
        self.result["review"] = "disputed"
        self.check("must be established and accepted")
        self.result["review"] = "accepted"
        self.review["domain"] = "D000002"
        self.check("outside the assessment scope")
        self.review["domain"] = "D000001"
        self.square["specialized_assessments"] = [deepcopy(self.review)]
        self.check("Duplicate complexity assessment")
        del self.square["specialized_assessments"]
        del self.result["problems"]
        self.check("does not address a core problem")

    def test_missing_links_are_suggestions_only(self):
        del self.result["problems"]
        del self.square["complexity_assessment"]
        del self.obj["specialized_assessments"]
        for path, item in self.data.items():
            dest = self.root / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(json.dumps(item), encoding="utf-8")
        records, errors, warnings = lint(self.root)
        self.assertEqual(errors, [])
        self.assertIn("possible link to Q000001", " ".join(warnings))
        self.assertNotIn("problems", records["R000001"])
        self.assertEqual(status_for(self.square, records), "unassessed")

    def test_domain_specific_colors(self):
        del self.square["complexity_assessment"]
        del self.obj["specialized_assessments"]
        for claim in (self.problem, self.result):
            del claim["domain"]
            claim["assumptions"] = [{"parameter": "R", "predicate": "characteristic-equal", "value": 2}]
        self.obj["literature_searches"] = [self.search]
        records = self.check()
        self.assertEqual(status_for(self.obj, records), "unassessed")
        self.assertEqual(status_for(self.obj, records, domain="D000001"), "nothing-known")
        self.result["review"] = "unreviewed"
        self.assertEqual(status_for(self.obj, self.check()), "nothing-known")

    def add_census(self):
        """The census of two-dimensional algebras over F_2, with its parent family and field."""
        family = load(ROOT / "families/two-dimensional-algebras/family.yml")
        family["censuses"] = family["censuses"][:1]
        self.data["families/two-dimensional-algebras/family.yml"] = family
        for name in ("census-2d-f2.csv.gz", "census-2d.c"):
            self.data[f"families/two-dimensional-algebras/{name}"] = (ROOT / "families/two-dimensional-algebras" / name).read_bytes()
        self.data["families/small-finite-field-algebras/family.yml"] = load(ROOT / "families/small-finite-field-algebras/family.yml")
        for q in (2, 3):
            self.data[f"domains/finite-field-{q}/domain.yml"] = load(ROOT / f"domains/finite-field-{q}/domain.yml")
        return family, family["censuses"][0]

    def test_census_tables(self):
        family, census = self.add_census()
        records = self.check()
        self.assertEqual(records["F000002"]["dimension"], 2)
        census["members"] = 53
        self.check("has 52 rows, not 53")
        census["members"] = 52
        census["domain"] = "D000004"
        self.check("names a domain with 3 elements")
        census["domain"] = "D000003"
        census["sha256"] = "0" * 64
        self.check("does not match its sha256")
        census["sha256"] = load(ROOT / "families/two-dimensional-algebras/family.yml")["censuses"][0]["sha256"]
        del census["columns"]["orbit_size"]
        self.check("has columns code, tr, br, orbit_size")
        census["columns"]["orbit_size"] = {"description": "Size of the class."}
        family["censuses"].append(dict(census, checks="A second table for the same field."))
        self.check("at most one census for each field")
        del family["censuses"][1]
        del family["dimension"]
        self.check("dimension")
        family["dimension"] = 2
        self.data["families/small-finite-field-algebras/family.yml"]["parent"] = "F000002"
        self.check("Cycle in parents")

    def test_parameter_domain(self):
        self.obj["parameters"]["R"]["domain"] = "D000001"
        self.check()
        self.obj["parameters"]["R"]["domain"] = "D000099"
        self.check("refers to missing record D000099")

    def test_literature_searches(self):
        # nothing known is shown only after a search that covered every measure found nothing
        mult = self.data["maps/quaternion-multiplication/map.yml"]
        self.assertEqual(status_for(mult, self.check()), "unassessed")
        mult["literature_searches"] = [self.search]
        self.assertEqual(status_for(mult, self.check()), "nothing-known")
        limited = dict(self.search, measures=[{"id": "MEAS000001", "version": 1}])
        mult["literature_searches"] = [limited]
        self.assertEqual(status_for(mult, self.check()), "unassessed")
        mult["literature_searches"] = [dict(self.search, outcome="results-found")]
        self.assertEqual(status_for(mult, self.check()), "unassessed")
        # a search limited to one domain supports nothing known for that domain only
        mult["literature_searches"] = [dict(self.search, domain="D000002")]
        records = self.check()
        self.assertEqual(status_for(mult, records), "unassessed")
        self.assertEqual(status_for(mult, records, domain="D000002"), "nothing-known")
        self.assertEqual(status_for(mult, records, domain="D000001"), "unassessed")
        # accepted results take precedence over an earlier search that found nothing
        del self.square["complexity_assessment"]
        self.square["literature_searches"] = [self.search]
        self.assertEqual(status_for(self.square, self.check()), "unassessed")
        # a search names what it searched and refers only to recorded measures and references
        mult["literature_searches"] = [{"date": "2026-12-21", "outcome": "no-results"}]
        self.check("literature_searches")
        mult["literature_searches"] = [dict(self.search, references=["P000009"])]
        self.check("P000009")
        mult["literature_searches"] = [dict(limited, measures=[{"id": "MEAS000002", "version": 1}])]
        self.check("MEAS000002")

    def test_model_and_dimensions(self):
        self.model["operations"].remove("subtract")
        self.check("Model does not permit subtract")
        self.model["operations"].append("subtract")
        self.model["arities"] = [2]
        self.check("Incorrect arity")
        self.model["arities"] = [1]
        self.square["output"]["dimension"] = 3
        self.check("disagrees with O000004")

    def test_pareto_components(self):
        measure = dict(id="MEAS000002", version=1, name="Work", slug="work",
                       summary="Count two costs.", definition="Count together.", objective="pareto-minimize",
                       components={k: dict(measure={"id": "MEAS000001", "version": 1}, direction="minimize")
                                   for k in ("x", "y")})
        self.data["measures/MEAS000002/v1.yml"] = measure
        for entry in (self.result, self.problem):
            entry["measure"] = {"id": "MEAS000002", "version": 1}
        self.problem["objective"] = "complete-frontier"
        del self.result["algorithms"]
        self.result.update(relation="attainable-point", value={"costs": {"x": 7, "z": 7}})
        self.result["problems"][0]["role"] = "partial-progress"
        self.check("Cost vector components disagree")
        self.result["value"]["costs"] = {"x": 7, "y": 7}
        self.check()

    def test_definitions(self):
        self.result["model"]["version"] = 2
        self.check("missing record ('MOD000001', 2)")
        self.result["model"]["version"] = 1
        self.measure["costs"]["absent"] = 2
        self.check("Operations absent")
        del self.measure["costs"]["absent"]
        self.model["map_kinds"] = ["multilinear"]
        del self.model["polynomial_equalities"]
        self.check("Incompatible map kind")
        self.model["map_kinds"] = ["polynomial"]
        self.model["polynomial_equalities"] = ["pointwise"]
        self.check("Incompatible polynomial equality")

    def test_results(self):
        self.result["problems"][0]["role"] = "resolves"
        self.check("Relation cannot serve as resolves")
        self.result["problems"][0]["role"] = "upper-bound"
        self.result["assumptions"] = [{"parameter": "R", "predicate": "nonzero-ring"}]
        self.check("additional assumptions")
        self.result["assumptions"] = [{"parameter": "R", "predicate": "characteristic-equal", "value": 2}]
        self.check("Characteristic conflict")
        del self.result["assumptions"]
        self.verification["target"] = {"algorithm": "A000001"}
        self.check("does not verify")
        self.result["dependencies"] = ["R000001"]
        self.check("Cycle in dependencies")

    def test_implementation_chain(self):
        self.data["algorithms/A000002.yml"] = dict(self.algorithm, id="A000002", slug="other")
        self.impl["algorithm"] = "A000002"
        self.check("different algorithms")
        self.impl["algorithm"] = "A000001"
        self.bench["map"] = "M000001"
        self.check("computes a different map")

    def test_measurements(self):
        self.run["ratios"][0]["numerator"] = "other"
        self.check("Invalid ratio participants")
        self.run["measurements"]["other"] = {"value": 1}
        self.check("Unknown participant")
        self.run.pop("timing")
        self.run["accuracy"] = dict(reference="Exact.", error_evaluation="Absolute.",
                                    metrics={"err": dict(name="Error", unit="1", direction="minimize",
                                                         definition="Maximum distance.")})
        self.run["measurements"] = {"a": {"typo": {"mean": 1}}, "b": {"err": {"mean": 2}}}
        self.run["ratios"][0].update(numerator="a", metric="err")
        self.check("Unknown accuracy metric")
        self.run["measurements"]["a"] = {"err": {"mean": 1}}
        self.check()
        self.run["ratios"][0]["metric"] = "missing"
        self.check("unmeasured metric")

    def test_sidecars(self):
        path = "circuits/square/code.yml"
        self.data[path]["gates"][0]["op"] = "divide"
        self.check("Division-free")
        self.data[path] = dict(self.code, outputs=["i"])
        self.check("Coordinate counts")
        self.data[path] = self.code
        self.circuit["file"] = "missing.yml"
        self.check("Missing or unsafe file")

    def test_bindings_and_duplicates(self):
        self.square["inputs"][0]["bindings"] = {}
        self.check("must name exactly")
        self.square["inputs"][0]["bindings"] = {"R": {"parameter": "R"}}
        self.data["maps/duplicate.yml"] = self.square
        self.check("Duplicate record")
        self.data["maps/duplicate.yml"] = "id: M000001\nid: M000002\n"
        self.check("Duplicate key")
        self.data["maps/duplicate.yml"] = dict(self.square, id="M000009", slug="other", references=["P000099"])
        self.check("missing record P000099")

    def test_inventory_catches_misplaced_files(self):
        self.check()
        for path in ("results/subdir/bad.yml", "typo/one.yml", "maps/quaternion-squaring/unused.json",
                     "misspelled/record.yaml", "results/bad.yml", "problems/foo/problem.yml"):
            with self.subTest(file=path):
                dest = self.root / path
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_text("{}", encoding="utf-8")
                self.assertIn(path, "\n".join(lint(self.root)[1]))
                dest.unlink()
        self.assertEqual(lint(self.root)[1], [])

    def test_filename_and_directory_identity(self):
        self.check()
        for path, other in (("results/R000001.yml", "results/R999999.yml"),
                            ("objects/quaternions/object.yml", "objects/typo/object.yml"),
                            ("references/P000002.yml", "references/other.yml")):
            with self.subTest(file=path):
                dst = self.root / other
                dst.parent.mkdir(parents=True, exist_ok=True)
                (self.root / path).rename(dst)
                self.assertIn("must match", "\n".join(lint(self.root)[1]))
                dst.rename(self.root / path)

    def test_bound_objects_and_claims(self):
        first = self.square["inputs"][0]
        first["bindings"]["rows"] = 4
        self.check("must name exactly")
        first["bindings"] = {"R": "D999999"}
        self.check("missing record D999999")
        first["bindings"] = {"R": "D000001"}
        self.check()
        first["object"] = "O999999"
        self.check("missing record O999999")
        first["object"] = "O000004"
        self.result["problems"][0]["role"] = "lower-bound"
        self.check("Relation cannot serve as lower-bound")

    def test_discovered_program_checks(self):
        code = self.data["circuits/square/code.yml"]
        for patch, text in (({"args": ["aa", "b"]}, "before it is defined"),
                            ({"id": "a"}, "Repeated input")):
            old = code["gates"][0]
            code["gates"][0] = dict(old, **patch)
            self.check(text)
            code["gates"][0] = old
        code["outputs"][0] = "missing"
        self.check("Undefined output")

    def test_review_and_sat_defaults(self):
        self.verification.update(method="sat-certificate", sat={"format": "drat", "delivery": "stored"},
                                 artifacts=[{"role": "formula", "path": "example.cnf"},
                                            {"role": "certificate", "path": "example.drat"}])
        self.result["references"] = ["P000002"]
        records = self.check()
        for key in ("A000001", "C000001"):
            self.assertEqual(records[key]["review"], "unreviewed")
        self.assertEqual(records["V000001"]["sat"]["expected_result"], "unsat")
        self.assertNotIn("runs", records["V000001"])
        self.verification["sat"]["expected_result"] = "sat"
        self.check("unsat")
        del self.verification["sat"]["expected_result"]
        del self.result["review"]
        self.check("'review' is a required property")
        self.result["review"] = "accepted"
        del self.result["evidence"]
        self.check("'evidence' is a required property")

    def test_feasibility_needs_a_question_and_a_condition(self):
        from tools.catalogue import validator
        v = validator("problem")
        question = dict(self.problem)
        del question["name"]
        self.assertFalse(v.is_valid(question))
        question["statement"] = "What is the minimum product count?"
        v.validate(question)
        question = dict(self.problem, objective="feasibility")
        self.assertFalse(v.is_valid(question))
        v.validate(dict(question, statement="Can the map be computed with the model's allowed constants?"))
        v.validate(dict(question, constraints=[dict(measure=question["measure"], relation="at-most", value=7)]))

    def test_properties_and_scope(self):
        def assertion(value, *facts):
            item = dict(property="associative", value=value)
            if facts:
                item["assumptions"] = [dict(parameter="R", **fact) for fact in facts]
            return item

        real = dict(predicate="equals-domain", domain="D000001")
        char_zero = dict(predicate="characteristic-equal", value=0)
        char_two = dict(predicate="characteristic-equal", value=2)
        nonzero = dict(predicate="nonzero-ring")
        for a, b in ((assertion(True), assertion(False, real)),
                     (assertion(True, real), assertion(False, char_zero)),
                     (assertion(True, nonzero), assertion(False, nonzero, char_two))):
            self.obj["properties"] = [a, b]
            self.check("Conflicting values for associative")
        self.obj["properties"] = [assertion(True, real), assertion(False, char_two)]
        self.check()
        self.obj["properties"] = [assertion(True, char_zero),
                                  assertion(False, dict(predicate="custom", condition="A chosen base change."))]
        (self.root / "objects/quaternions/object.yml").write_text(json.dumps(self.obj), encoding="utf-8")
        _, errors, warnings = lint(self.root)
        self.assertEqual(errors, [])
        self.assertIn("possibly overlapping", " ".join(warnings))

    def test_circuit_cost_under_scalar_classification(self):
        self.model["operations"].append("scalar-multiply")
        code = self.data["circuits/square/code.yml"]
        code["constants"] = {"one": 1}
        code["gates"][7:8] = [dict(id="two", op="add", args=["one", "one"]),
                               dict(id="twice_a", op="multiply", args=["two", "a"])]
        self.measure.update(aggregation_rule="weighted-sum",
                            costs={"multiply": 1, "scalar-multiply": 0, "add": 0, "subtract": 0})
        cost = dict(model=self.result["model"], measure=self.result["measure"],
                    relation="exact", value=7, derivation="Seven products of input-dependent values.")
        self.circuit["costs"] = [cost]
        self.check()
        self.measure["costs"]["scalar-multiply"] = {"expression": "1/2"}
        self.check("Weighted gate cost 15/2")
        cost["value"] = {"expression": "15/2"}
        self.check()
        del self.measure["costs"]["scalar-multiply"]
        self.check("Missing weight for scalar-multiply")
        self.model["operations"].remove("scalar-multiply")
        cost["value"] = 8
        self.check()

