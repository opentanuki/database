"""Integration tests use synthetic linked records in temporary catalogues."""

import json
import tempfile
import unittest
from copy import deepcopy
from pathlib import Path

from tools.assessments import COLORS, status_for
from tools.catalogue import ROOT
from tools.lint import lint, load
from tools.relationships import realization_links


# the squaring program of maps/quaternion-squaring as a circuit file
SQUARE = """\
input a b c d
output real i j k
aa = a * a
bb = b * b
cc = c * c
dd = d * d
real = aa - bb - cc - dd
twice_a = 2*a
i = twice_a * b
j = twice_a * c
k = twice_a * d
"""


def hamilton(wrong=False):
    """A circuit file for quaternion multiplication in the basis 1, i, j, k, with one sign changed when wrong."""
    signs = [[1, -1, -1, -1], [1, 1, 1, -1], [1, -1, 1, 1], [1, 1, -1, 1]]
    pairs = [[(0, 0), (1, 1), (2, 2), (3, 3)], [(0, 1), (1, 0), (2, 3), (3, 2)],
             [(0, 2), (1, 3), (2, 0), (3, 1)], [(0, 3), (1, 2), (2, 1), (3, 0)]]
    if wrong:
        signs[2][1] = 1
    lines = ["input x0 x1 x2 x3", "input y0 y1 y2 y3", "output z0 z1 z2 z3"]
    for k in range(4):
        terms = []
        for sign, (r, s) in zip(signs[k], pairs[k]):
            lines.append(f"p{k}{r}{s} = x{r} * y{s}")
            terms.append(("- " if sign < 0 else "+ ") + f"p{k}{r}{s}")
        lines.append(f"z{k} = " + " ".join(terms)[2:])
    return "\n".join(lines) + "\n"


def formalization(key):
    """The evidence entry that cites a circuit's generated Lean proof."""
    return [dict(role="formalization", citation=dict(reference="P000002", path=f"circuits/Circuits/{key}.lean",
                                                     declaration=f"Circuits.{key}.correct"))]


class CatalogueGraph(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.data = {}
        # Keep the fixture closed under references even as the live articles acquire
        # new cross-links. The full catalogue is exercised by test_repository.
        for path in ["domains/real-numbers/domain.yml", "domains/integers/domain.yml", "references/P000002.yml"]:
            self.data[path] = load(ROOT / path)

        def example(path, *fields):
            source = load(ROOT / path)
            self.data[path] = {key: source[key] for key in
                               ("id", "name", "slug", "summary", "parameters", "tags", "base_ring", *fields)}
            return self.data[path]

        self.obj = example("objects/quaternions/object.yml", "construction", "dimension", "basis")
        example("maps/quaternion-multiplication/map.yml", "kind", "inputs", "output", "definition")
        self.square = example("maps/quaternion-squaring/map.yml", "kind", "inputs", "output",
                              "definition", "polynomial", "operation")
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
                            model=model.copy(), file="square.txt", fused_multiply_add=False,
                            evidence=formalization("C000001"))
        self.data["circuits/square/circuit.yml"] = self.circuit
        self.data["circuits/square/square.txt"] = SQUARE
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

    def write_and_lint(self):
        for path, item in self.data.items():
            dest = self.root / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            if isinstance(item, bytes):
                dest.write_bytes(item)
            else:
                dest.write_text(json.dumps(item) if isinstance(item, dict) else item, encoding="utf-8")
        return lint(self.root)

    def check(self, error=None):
        records, errors, warnings = self.write_and_lint()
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
            dest.write_text(item if isinstance(item, str) else json.dumps(item), encoding="utf-8")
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
        family.pop("references", None)
        family["censuses"] = family["censuses"][:1]
        self.data["families/two-dimensional-algebras/family.yml"] = family
        for name in ("census-2d-f2.csv.gz", "census-2d.c"):
            self.data[f"families/two-dimensional-algebras/{name}"] = (ROOT / "families/two-dimensional-algebras" / name).read_bytes()
        self.data["families/small-finite-field-algebras/family.yml"] = load(ROOT / "families/small-finite-field-algebras/family.yml")
        self.data["families/small-finite-field-algebras/family.yml"].pop("references", None)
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
        self.check("square.txt: line 7: the model does not permit subtract")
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

    def add_kernels(self):
        self.project = dict(id="S000001", name="Example", slug="example", type="library",
                            summary="Quaternion operations.")
        self.data["software/example/software.yml"] = self.project
        self.impl.update(software="S000001", language="C", architectures=["x86-64"],
                         data_types=["float64"], optional_instruction_sets=["avx2", "avx512f"])
        self.bench["environment"]["architecture"] = "AMD64"
        for i, (alias, isa) in enumerate([("a", "avx2"), ("b", "avx512f")], 1):
            key = f"K{i:06}"
            self.data[f"kernels/{key}.yml"] = dict(
                id=key, name=f"square-{isa}", implementation="I000001", circuit="C000001",
                source=dict(revision="a" * 40, path=f"kernels/square/{isa}.c"),
                architecture="x86_64", instruction_sets=[isa], data_types=["float64"])
            self.bench["implementations"][alias].update(kernel=key, instruction_sets=[isa.upper()])
        self.kernel = self.data["kernels/K000001.yml"]

    def test_kernel_navigation(self):
        self.add_kernels()
        self.square["featured_software"] = self.obj["featured_software"] = ["S000001"]
        self.square["featured_kernels"] = ["K000002"]
        records = self.check()
        links = realization_links(records)
        self.assertEqual(links, realization_links(dict(reversed(list(records.items())))))
        for key in ("M000002", "A000001", "C000001", "I000001", "S000001", "B000001"):
            self.assertEqual(links[key]["kernels"], ["K000001", "K000002"])
        self.assertEqual(links["K000001"], dict(algorithm="A000001", map="M000002", circuit="C000001",
                         implementation="I000001", software="S000001", benchmarks=["B000001"]))
        self.assertEqual(links["O000004"]["software"], ["S000001"])
        self.assertEqual(links["S000001"]["maps"], ["M000002"])
        self.assertNotIn("kernels", records["C000001"])
        # A comparison with an unlabelled routine must not credit every kernel.
        del self.bench["implementations"]["b"]["kernel"]
        links = realization_links(self.check())
        self.assertNotIn("benchmarks", links["K000002"])

    def test_software_without_known_implementation(self):
        self.add_kernels()
        del self.impl["software"]
        self.project["supports"] = dict(objects=[dict(object="O000004", domain="D000001")],
                                        maps=[dict(map="M000001", version="2.0")])
        self.obj["featured_software"] = ["S000001"]
        links = realization_links(self.check())
        self.assertEqual(links["M000001"]["software"], ["S000001"])
        self.assertNotIn("software", links["M000002"])
        self.square["featured_software"] = ["S000001"]
        self.check("Unrelated featured software")
        del self.square["featured_software"]
        support = self.project["supports"]["objects"][0]
        support["parameters"] = {"n": 3}
        self.check("Undeclared parameter or option n")
        del support["parameters"]
        support["assumptions"] = [dict(parameter="R", predicate="characteristic-equal", value=2)]
        self.check("Characteristic conflict")
        self.project["supports"]["maps"][0]["map"] = "M999999"
        self.check("missing record M999999")

    def test_kernel_cardinality(self):
        self.add_kernels()
        self.data["circuits/alternate/circuit.yml"] = dict(self.circuit, id="C000002", slug="alternate",
                                                file="alt.txt")
        self.data["circuits/alternate/alt.txt"] = SQUARE
        self.kernel["circuit"] = "C000002"
        self.check("use different circuits")
        del self.impl["circuit"]
        self.check()
        alternate = dict(self.algorithm, id="A000002", slug="other")
        del alternate["featured_implementations"]
        self.data["algorithms/A000002.yml"] = alternate
        self.data["circuits/alternate/circuit.yml"]["algorithm"] = "A000002"
        self.check("use different algorithms")
        self.kernel["circuit"] = "C000001"
        self.kernel["fallback"] = dict(circuit="C000002", when="Recompute small outputs.")
        links = realization_links(self.check())
        self.assertEqual(links["C000002"]["fallback_for"], ["K000001"])
        self.assertNotIn("kernels", links["C000002"])
        alternate["map"] = "M000001"
        self.check("Fallback computes a different map")
        self.kernel["fallback"]["circuit"] = "C000001"
        self.check("fallback must use a different circuit")
        del self.kernel["circuit"]
        self.check("'circuit' is a required property")

    def test_kernel_constraints(self):
        self.add_kernels()
        for patch, error in [
            (dict(implementation="I999999"), "missing record I999999"),
            (dict(circuit="C999999"), "missing record C999999"),
            (dict(architecture="aarch64"), "Unsupported kernel architecture"),
            (dict(instruction_sets=["neon"]), "Arm extension"),
            (dict(instruction_sets=["sse2"]), "Unsupported kernel instruction set"),
            (dict(data_types=["float32"]), "Unsupported kernel coefficient type"),
            (dict(symbols={"float32": "square"}), "symbols must cover"),
            (dict(source=dict(path="../outside.c", revision="a" * 40)), "source.path"),
            (dict(source=dict(path="kernels/square.c", revision="main")), "source.revision"),
            (dict(map="M000001"), "Additional properties"),
        ]:
            with self.subTest(patch=patch):
                self.data["kernels/K000001.yml"] = dict(self.kernel, **patch)
                self.check(error)
        self.data["kernels/K000001.yml"] = self.kernel
        self.data["maps/quaternion-multiplication/map.yml"]["featured_kernels"] = ["K000001"]
        self.check("Unrelated featured kernels")

    def test_kernels_cite_a_revision(self):
        self.add_kernels()
        del self.kernel["source"]["revision"]
        _, errors, warnings = self.write_and_lint()
        self.assertEqual(errors, [])
        self.assertEqual(warnings, ["kernels/K000001.yml — No source revision; add the commit of "
                                    "opentanuki/kernels that contains the routine"])
        self.kernel["source"]["revision"] = "a" * 40
        self.check()

    def test_benchmark_kernel_consistency(self):
        self.add_kernels()
        self.data["implementations/I000002.yml"] = dict(self.impl, id="I000002", slug="other")
        participant = self.bench["implementations"]["a"]
        for patch, error in [
            (dict(kernel="K999999"), "missing record K999999"),
            (dict(id="I000002"), "different implementation"),
            (dict(instruction_sets=["sse2"]), "lacks a required kernel instruction set"),
            (dict(revision="b" * 40), "revision mismatch"),
        ]:
            with self.subTest(patch=patch):
                self.bench["implementations"]["a"] = dict(participant, **patch)
                self.check(error)
        self.bench["implementations"]["a"] = participant
        self.bench["environment"]["architecture"] = "arm64"
        self.check("Benchmark architecture mismatch")
        self.bench["environment"]["architecture"] = "x86-64"
        self.bench["arithmetic"]["input"] = "float32"
        self.check("Unsupported kernel input type")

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
        path = "circuits/square/square.txt"
        self.data[path] = SQUARE.replace("output real i j k", "output real i j")
        self.check("square.txt: line 2: output has 3 coordinates, and the map's has 4")
        self.data[path] = SQUARE.replace("k = twice_a * d", "k = twice_a / d + a")
        self.check("square.txt: line 11: a quotient stands alone on its line, as twice_a / d")
        self.data[path] = SQUARE
        self.circuit["file"] = "missing.txt"
        self.check("Missing or unsafe file")
        self.circuit["file"] = "square.yml"
        self.check("file")
        self.circuit["file"] = "square.txt"
        self.data["circuits/square/notes.txt"] = "input a\noutput a\n"
        self.check("circuits/square/notes.txt — Unrecognized data file or unreferenced attachment")

    def test_circuits_cite_a_formalization(self):
        del self.circuit["evidence"]
        _, errors, warnings = self.write_and_lint()
        self.assertEqual(errors, [])
        self.assertEqual(warnings, ["circuits/square/circuit.yml — No formalization in evidence; cite the generated "
                                    "Lean proof that the circuit computes its map"])
        self.circuit["evidence"] = [dict(role="construction", derivation="Expand the square.")]
        self.assertEqual(len(self.write_and_lint()[2]), 1)
        self.circuit["evidence"] += formalization("C000001")
        self.check()

    def test_external_lean_proofs(self):
        # the fixture's formalization P000002 lies outside lean-proofs, so its proofs may be marked external
        citation = self.circuit["evidence"][0]["citation"]
        citation["external"] = True
        self.check()
        del citation["declaration"]
        self.check("'declaration' is a dependency of 'external'")
        citation["declaration"] = "Circuits.C000001.correct"
        self.data["references/P000500.yml"] = load(ROOT / "references/P000500.yml")
        citation["reference"] = "P000500"
        self.check("P000500 is the catalogue's own Lean library")
        citation["reference"] = "P000002"
        self.verification["source"]["external"] = True
        self.verification["source"]["declaration"] = "Example.identity"
        self.check("A verification states the origin of each run")
        del self.verification["source"]["external"]
        # a run by the catalogue that rebuilds the proof for the record contradicts the mark
        self.result["evidence"].append(dict(role="formalization", citation=dict(
            reference="P000002", path="Example.lean", declaration="Example.identity", revision="a" * 40,
            external=True)))
        self.verification["runs"] = [dict(date="2026-12-21", origin="author-reported", outcome="passed")]
        self.check()
        self.verification["runs"][0]["origin"] = "opentanuki"
        self.check("V000001 rebuilt the proof in P000002 for R000001, so it is not external")

    def test_circuit_tags_and_hypotheses(self):
        path = "circuits/square/square.txt"
        # 2ab as the fused a*b + ab, which the fixture's model permits as a product and an addition
        self.data[path] = SQUARE.replace("i = twice_a * b", "ab = a * b\ni = fma(a, b, ab)")
        self.check("square.txt: line 10: fused_multiply_add is false, and this line is an fma gate")
        self.circuit["fused_multiply_add"] = True
        self.check()
        self.data[path] = SQUARE
        self.check("fused_multiply_add is true, and the program has no fma line")
        self.circuit["fused_multiply_add"] = False
        del self.circuit["fused_multiply_add"]
        self.check("'fused_multiply_add' is a required property")
        self.circuit["fused_multiply_add"] = False
        # a nonvanishing hypothesis belongs to a program that divides, which the division-free model forbids
        self.circuit["nonvanishing"] = {"polynomials": ["a^2 + b^2"]}
        self.check("square.txt: the program divides by no wire, so the record states no nonvanishing hypothesis")
        del self.circuit["nonvanishing"]
        self.data[path] = SQUARE.replace("k = twice_a * d", "n = a + b\nk = d / n")
        self.check("square.txt: the program divides, so the record needs a nonvanishing hypothesis")
        self.circuit["nonvanishing"] = {"polynomials": ["a + b"]}
        self.check("square.txt: line 12: MOD000001 allows no division")
        # dividing by 3(a + b) also divides by 3, which must be invertible
        self.model.update(division_free=False, operations=["add", "multiply", "subtract", "divide"])
        self.data[path] = SQUARE.replace("k = twice_a * d", "n = a + b\nm = 3*n\nw = twice_a * d\nv = w * m\nk = v / m")
        self.check("square.txt: a divisor has the constant factor 3, which needs the assumption")
        self.circuit["assumptions"] = [{"parameter": "R", "predicate": "invertible", "value": 3}]
        self.check()
        del self.circuit["assumptions"]
        self.model.update(division_free=True, operations=["add", "multiply", "subtract"])
        del self.circuit["nonvanishing"]
        self.data[path] = SQUARE
        self.circuit["input_domain"] = {"equations": ["a^2 + b^2 + c^2 + d^2 = 1"]}
        self.check("MOD000001 requires correctness on every input, and the circuit has an input domain")
        self.circuit["input_domain"] = {"equations": ["a^2 + e^2 = 1"]}
        self.check("input_domain: equation 1: e is not an input of the circuit file")
        self.circuit["input_domain"] = {"equations": ["a^2 + b^2"]}
        self.check("input_domain")
        del self.circuit["input_domain"]
        # a constant is a wire that the fixture's model does not supply
        self.data[path] = SQUARE.replace("output real i j k", "constant one = 1\noutput real i j k").replace(
            "twice_a = 2*a", "twice_a = 2*a\nshifted = a + one")
        self.check("square.txt: line 2: MOD000001 supplies no constants")

    def test_circuit_against_the_map(self):
        path = "circuits/square/square.txt"
        self.data[path] = SQUARE.replace("real = aa - bb - cc - dd", "real = aa + bb - cc - dd")
        self.check("square.txt: the outputs real differ from the map's definition")
        # modulo 2 the sign of b^2 does not matter
        del self.data["benchmarks/B000001.yml"]
        (self.root / "benchmarks/B000001.yml").unlink()
        self.circuit["domain"] = "D000003"
        self.data["domains/finite-field-2/domain.yml"] = load(ROOT / "domains/finite-field-2/domain.yml")
        self.check()

    def test_circuits_for_the_same_map_agree(self):
        for key, slug, wrong in (("C000002", "hamilton", False), ("C000003", "typo", True)):
            self.data[f"circuits/{slug}/circuit.yml"] = dict(id=key, name=slug, slug=slug, algorithm="A000002",
                                                            file=f"{slug}.txt", fused_multiply_add=False,
                                                            evidence=formalization(key))
            self.data[f"circuits/{slug}/{slug}.txt"] = hamilton(wrong)
        self.data["algorithms/A000002.yml"] = dict(self.algorithm, id="A000002", slug="product", map="M000001")
        del self.data["algorithms/A000002.yml"]["featured_implementations"]
        self.check("circuits/typo/circuit.yml — The outputs z2 differ from those of C000002, which computes the same map")
        self.data["circuits/typo/typo.txt"] = hamilton()
        self.check()

    def test_denominators_need_invertible_scalars(self):
        path = "circuits/square/square.txt"
        self.data[path] = SQUARE.replace("twice_a = 2*a", "half = a/2\ntwice_a = 4*half")
        self.check("A coefficient divides by 2")
        self.circuit["assumptions"] = [{"parameter": "R", "predicate": "invertible", "value": 2}]
        self.check()
        del self.circuit["assumptions"]
        self.circuit["domain"] = "D000001"
        self.check()

    def test_isomorphic_maps(self):
        product = self.data["maps/quaternion-multiplication/map.yml"]
        other = dict(deepcopy(product), id="M000003", slug="other", name="Other product")
        self.data["maps/other/map.yml"] = other
        link = dict(type="isomorphic-to", map="M000001", bindings={"R": {"parameter": "R"}},
                    identification={"type": "identical"})
        other["relationships"] = [link]
        self.check()
        link["identification"] = {"type": "signed-permutation", "inputs": [[1, 2, 3, 4], [2, 1, -4, 3]],
                                  "output": [1, -2, 4, 3]}
        self.check()
        link["identification"]["output"] = [1, -2, 3]
        self.check("lists 3 basis vectors for a space of dimension 4")
        link["identification"]["output"] = [1, -2, 2, 3]
        self.check("is not a signed permutation")
        identity = [[int(i == j) for j in range(4)] for i in range(4)]
        link["identification"] = {"type": "basis-change", "inputs": [identity, identity],
                                  "output": [[1, 1, 0, 0], [1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]}
        self.check("is not invertible")
        link["identification"] = {"type": "identical"}
        product["relationships"] = [dict(type="isomorphic-to", map="M000003", bindings={"R": {"parameter": "R"}})]
        self.check("declare it on one map only")
        del product["relationships"]
        self.square["relationships"] = [dict(link, map="M000001")]
        self.check("identifies maps with 1 and 2 inputs")
        self.square["relationships"] = [dict(link, type="diagonal-of")]
        self.check("'isomorphic-to' was expected")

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
        path = "circuits/square/square.txt"
        for old, new, text in (("i = twice_a * b", "i = twice * b", "line 9: twice is used before it is defined"),
                               ("aa = a * a", "a = a * a", "line 3: a is already defined on line 1"),
                               ("output real i j k", "output real i j m", "line 2: the output m is never defined")):
            self.data[path] = SQUARE.replace(old, new)
            self.check(text)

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
        self.measure.update(aggregation_rule="weighted-sum",
                            costs={"multiply": 1, "scalar-multiply": 0, "add": 0, "subtract": 0})
        cost = dict(model=self.result["model"], measure=self.result["measure"],
                    relation="exact", value=7, derivation="Seven products of input-dependent values.")
        self.circuit["costs"] = [cost]
        self.check()
        self.measure["costs"]["scalar-multiply"] = {"expression": "1/2"}
        self.check("the weight of scalar-multiply in MEAS000001 is not a number")
        self.measure["costs"]["scalar-multiply"] = 0.5
        self.check("The circuit file gives the cost 15/2, which conflicts with exact 7")
        cost["value"] = {"expression": "15/2"}
        self.check()
        cost["relation"] = "upper-bound"
        cost["value"] = 7
        self.check("conflicts with upper-bound 7")
        cost["relation"] = "lower-bound"
        self.check()
        cost["relation"] = "exact"
        del self.measure["costs"]["scalar-multiply"]
        self.check("MEAS000001 gives no weight for scalar-multiply")
        self.model["operations"].remove("scalar-multiply")
        cost["value"] = 8
        self.check()
        self.model["operations"].remove("multiply")
        self.measure["costs"] = {"add": 0, "subtract": 0}
        self.check("square.txt: line 3: the model does not permit multiply")
