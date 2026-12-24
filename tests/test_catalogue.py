"""Synthetic fixtures exercise the formats without adding claims to the catalogue."""

import tempfile
import unittest
from copy import deepcopy
from pathlib import Path

import yaml
from jsonschema import Draft202012Validator, ValidationError

from tools.catalogue import REGISTRY, ROOT, SCHEMAS, bind_object, read_definition, validate, validator


def load(path):
    return yaml.safe_load((ROOT / path).read_text(encoding="utf-8"))


def nodes(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from nodes(child)
    elif isinstance(value, list):
        for child in value:
            yield from nodes(child)


class Catalogue(unittest.TestCase):
    def test_schemas_and_offline_resolution(self):
        for name, doc in SCHEMAS.items():
            with self.subTest(schema=name):
                self.assertEqual(doc["$id"], f"https://opentanuki.com/schemas/v1/{name}.schema.json")
                Draft202012Validator.check_schema(doc)
                resolver = REGISTRY.resolver(base_uri=doc["$id"])
                for node in nodes(doc):
                    if "$ref" in node:
                        resolver.lookup(node["$ref"])
                    if node.get("type") == "object":
                        for key, field in node.get("properties", {}).items():
                            target = resolver.lookup(field["$ref"]).contents if "$ref" in field else {}
                            self.assertTrue(field.get("description") or target.get("description"), key)

    def test_vocabulary(self):
        terms = load("vocabulary/terms.yml")
        defs = SCHEMAS["common"]["$defs"]
        self.assertEqual(terms["parameter_types"], defs["parameterType"]["enum"])
        self.assertEqual(terms["scalar_types"], defs["scalarType"]["enum"])
        self.assertEqual(terms["predicates"], defs["assumption"]["properties"]["predicate"]["enum"])
        self.assertLessEqual(set(terms["scalar_types"]), set(terms["parameter_types"]))

    def test_identifiers_and_lifecycle(self):
        v = validator("common", "objectId")
        for key in ("O000004", "O999999", "O1000000"):
            v.validate(key)
        for key in ("O0000004", "O00004", "O000004\n", "M000004", "o000004"):
            self.assertFalse(v.is_valid(key))
        obj = load("objects/quaternions/object.yml")
        obj["contributors"] = [{"given": "A", "family": "B", "handle": "ab"}]
        retirement = {"status": "merged", "reason": "Duplicate construction."}
        for target in (None, "M000001", obj["id"]):
            with self.subTest(target=target), self.assertRaises((ValueError, ValidationError)):
                lifecycle = dict(retirement, replaced_by=target) if target else retirement
                validate("object", dict(obj, lifecycle=lifecycle))
        validate("object", dict(obj, lifecycle=dict(retirement, replaced_by="O000009")))

    def test_version_pins(self):
        model = dict(id="MOD000001", name="Circuits", slug="circuits", summary="Arithmetic gates.",
                     definition="Allow two inputs per gate.", correctness="Outputs agree on all inputs.")
        measure = dict(id="MEAS000001", name="Gates", slug="gates", summary="Circuit size.",
                       definition="Count every gate.", objective="minimize")
        with tempfile.TemporaryDirectory() as directory:
            for kind, data in (("model", model), ("measure", measure)):
                parent = Path(directory, kind + "s", data["id"])
                parent.mkdir(parents=True)
                ref = {"id": data["id"], "version": 1}
                for n in (1, 2):
                    doc = dict(data, version=n, definition=f"Definition number {n}.")
                    (parent / f"v{n}.yml").write_text(yaml.safe_dump(doc), encoding="utf-8")
                self.assertEqual(read_definition(kind, ref, directory)["definition"], "Definition number 1.")
                with self.assertRaises(FileNotFoundError):
                    read_definition(kind, dict(ref, version=3), directory)
                (parent / "v1.yml").write_text(yaml.safe_dump(doc), encoding="utf-8")
                with self.assertRaises(ValueError):
                    read_definition(kind, ref, directory)
                self.assertFalse(validator(kind).is_valid(data))
                self.assertFalse(validator("common", kind + "Reference").is_valid({"id": data["id"]}))

    def test_measure_objectives_and_costs(self):
        measure = dict(id="MEAS000001", version=1, name="Work", slug="work", summary="Gate costs.",
                       definition="Sum the costs.", objective="minimize", aggregation="Sum.",
                       costs={"multiply": {"expression": "3*n/2"}, "add": 1},
                       models=[{"id": "MOD000001", "version": 1}])
        validate("measure", measure)
        for objective in ("Minimize", "pareto minimize", "pareto-minimize", "other"):
            self.assertFalse(validator("measure").is_valid(dict(measure, objective=objective)))
        validate("measure", dict(measure, objective="other", objective_description="Compare costs by priority."))
        components = {
            name: {"measure": {"id": key, "version": 1}, "direction": "minimize"}
            for name, key in (("adds", "MEAS000002"), ("muls", "MEAS000003"))
        }
        validate("measure", dict(measure, objective="pareto-minimize", components=components))
        self.assertFalse(validator("measure").is_valid(dict(measure, models=["MOD000001"])))

    def test_domain_and_assumption_syntax(self):
        family = dict(id="D000010", name="Finite fields", slug="finite-fields", kind="family",
                      type="finite-field", summary="Fields of prime-power cardinality.",
                      definition="Finite fields up to isomorphism.", characteristic={"expression": "p"},
                      cardinality={"expression": "p^n", "latex": "p^n"},
                      parameters={"p": {"type": "prime"}, "n": {"type": "positive-integer"}})
        validate("domain", family)
        for cardinality in ("p^n", {"expression": "p**n"}, {"infinite": "continuum"}):
            self.assertFalse(validator("domain").is_valid(dict(family, cardinality=cardinality)))
        v = validator("common", "assumptions")
        v.validate([{"parameter": "R", "predicate": "characteristic-equal", "value": 2},
                    {"parameter": "S", "predicate": "equals-domain", "domain": "D000001"}])
        for bad in ({"characteristic": 2}, [{"predicate": "nonzero-ring"}],
                    [{"parameter": "R", "predicate": "characteristic-equal", "value": -1}],
                    [{"parameter": "R", "predicate": "equals-domain", "domain": "real-numbers"}],
                    [{"parameter": "R", "predicate": "nonzero-ring", "value": 2}],
                    [{"parameter": "R", "predicate": "custom"}]):
            self.assertFalse(v.is_valid(bad))
        self.assertFalse(validator("common", "parameterValues").is_valid({"R": "real-numbers"}))

    def test_local_inconsistencies(self):
        obj = load("objects/quaternions/object.yml")
        validate("object", dict(obj, featured_specializations=[{"domain": "D000001"}]))
        without_base = obj.copy()
        del without_base["base_ring"]
        self.assertFalse(validator("object").is_valid(without_base))
        # a search limited to a domain needs a base ring, even when no parameter is scalar
        search = {"date": "2026-12-21", "outcome": "no-results", "references": ["P000002"]}
        fixed = dict(without_base, parameters={"n": {"type": "positive-integer"}})
        self.assertTrue(validator("object").is_valid(dict(fixed, literature_searches=[search])))
        self.assertFalse(validator("object").is_valid(dict(fixed, literature_searches=[dict(search, domain="D000001")])))
        for patch in ({"dimension": 7}, {"base_ring": "S"},
                      {"featured_specializations": [{"domain": "D000001", "parameters": {"R": "D000002"}}]},
                      {"properties": obj["properties"] + [{"property": "unital", "value": False}]}):
            with self.assertRaises(ValueError):
                validate("object", dict(obj, **patch))
        multiplication = load("maps/quaternion-multiplication/map.yml")
        for place in (*multiplication["inputs"], multiplication["output"], multiplication["definition"]):
            self.assertEqual(bind_object(place, obj, {"R": "D000001"}), {"R": "D000001"})
            bindings = place.pop("bindings")
            self.assertFalse(validator("map").is_valid(multiplication))
            place["bindings"] = bindings

    def test_rectangular_matrices(self):
        size = {"type": "positive-integer"}
        ring = {"type": "commutative-unital-ring"}
        matrix = {"id": "O000010", "parameters": {"R": ring, "rows": size, "cols": size}}
        def space(rows, cols):
            def source(value):
                return {"parameter": value} if isinstance(value, str) else value
            return {"object": matrix["id"],
                    "bindings": {"R": source("K"), "rows": source(rows), "cols": source(cols)}}
        product = dict(id="M000010", kind="multilinear", name="Matrix product", slug="matrix-product",
                       summary="Multiply two rectangular matrices.", tags=["linear-algebra"],
                       parameters={"K": ring, "n": size, "m": size, "p": size}, base_ring="K",
                       inputs=[space("n", "m"), space("m", "p")], output=space("n", "p"),
                       definition={"type": "formula", "expression": "XY"})
        validate("map", product)
        values = {"K": "D000001", "n": 3, "m": 4, "p": 5}
        for item, rows, cols in zip([*product["inputs"], product["output"]], (3, 4, 3), (4, 5, 5)):
            self.assertEqual(bind_object(item, matrix, values), {"R": "D000001", "rows": rows, "cols": cols})
        self.assertEqual(bind_object(space({"expression": "2*n"}, 4), matrix, values)["rows"], 6)
        with self.assertRaises(ValueError):
            bind_object({"object": matrix["id"], "bindings": {"R": {"parameter": "K"}}}, matrix, values)
        with self.assertRaises(ValueError):
            validate("map", dict(product, output=space("undeclared", "p")))


class Claims(unittest.TestCase):
    def test_result_links_and_feasibility(self):
        model = {"id": "MOD000001", "version": 1}
        measure = {"id": "MEAS000001", "version": 1}
        scope = dict(map="M000001", domain="D000001", model=model, measure=measure,
                     constraints=[{"measure": measure, "relation": "at-most", "value": 10}])
        problem = dict(scope, id="Q000001", name="Can ten products suffice?", objective="feasibility")
        validate("problem", problem)
        claim = dict(scope, id="R000001", relation="feasible", status="established", review="unreviewed",
                     statement="A circuit within the budget exists.",
                     problems=[{"problem": problem["id"], "role": "resolves"}],
                     evidence=[{"role": "verification", "verification": "V000001"}])
        validate("result", dict(claim, algorithms=["A000001"]))
        validate("result", dict(claim, relation="infeasible", statement="No circuit meets the budget."))
        for patch in ({"relation": "exact"}, {"value": 1}, {"relation": "infeasible", "algorithms": ["A000001"]},
                      {"problems": ["Q000001"]}, {"problems": [{"problem": "R000001", "role": "resolves"}]},
                      {"evidence": [{"role": "proof", "verification": "V000001"}]},
                      {"evidence": [{"role": "verification", "verification": "V000001", "derivation": "Text."}]}):
            with self.subTest(patch=patch):
                self.assertFalse(validator("result").is_valid(dict(claim, **patch)))
        validate("result", dict(claim, relation="upper-bound", value={"expression": "2*n-1"},
                                problems=[{"problem": "Q000002", "role": "upper-bound"},
                                          {"problem": "Q000003", "role": "special-case"}]))

    def setUp(self):
        self.shared = dict(id="V000001", name="Two declarations", method="proof-assistant",
                           source={"reference": "P000002"}, checker={"name": "Lean", "version": "4"},
                           replay={"commands": ["lake build"], "success": "Both declarations compile."})
        self.scope = dict(coverage="full", statement="The expression equals zero.",
                          correspondence="This is the equality in the stated result.")

    def test_single_target(self):
        record = dict(self.shared, target={"result": "R000001"}, scope=self.scope,
                      source={"reference": "P000002", "path": "Example.lean"},
                      formalization={"statement": "theorem example_zero : (0 : Nat) = 0"},
                      runs=[{"date": "2026-12-21", "origin": "independent", "outcome": "passed"}])
        validate("verification", record)
        self.assertFalse(validator("verification").is_valid(dict(record, formalization={})))

    def test_shared_verification(self):
        targets = [
            dict(result=key, scope=self.scope, path="Example.lean", declaration=name,
                 formal_statement=f"theorem {name} : (0 : Nat) = 0")
            for key, name in (("R000001", "first_zero"), ("R000002", "second_zero"))
        ]
        outcomes = {"R000001": {"outcome": "passed", "observed_axioms": []},
                    "R000002": {"outcome": "failed", "notes": "Declaration rejected."}}
        run = dict(date="2026-12-21", origin="independent", outcomes=outcomes)
        record = dict(self.shared, targets=targets, runs=[run])
        validate("verification", record)
        for patch in ({"target": {"result": "R000001"}}, {"scope": self.scope},
                      {"targets": targets[:1]}, {"runs": [dict(run, outcome="passed")]},
                      {"runs": [dict(run, outcomes={"R000001": {"outcome": "passed"}})]}):
            self.assertFalse(validator("verification").is_valid(dict(record, **patch)))
        for key in ("formal_statement", "declaration", "scope"):
            broken = deepcopy(record)
            del broken["targets"][0][key]
            self.assertFalse(validator("verification").is_valid(broken))
        broken = deepcopy(record)
        broken["targets"][1]["result"] = "R000001"
        with self.assertRaisesRegex(ValueError, "Repeated"):
            validate("verification", broken)
        outcomes["R000099"] = outcomes.pop("R000002")
        with self.assertRaisesRegex(ValueError, "exactly"):
            validate("verification", record)


class AuditCases(unittest.TestCase):
    def test_strict_end_of_string(self):
        for definition, text in (("slug", "abc"), ("identifier", "abc"), ("relativePath", "abc/file.yml"),
                                 ("mapId", "M000001"), ("domainId", "D000001")):
            v = validator("common", definition)
            v.validate(text)
            for suffix in ("\n", "\r", "\r\n"):
                self.assertFalse(v.is_valid(text + suffix))
        for doc in SCHEMAS.values():
            for node in nodes(doc):
                self.assertFalse(node.get("pattern", "").endswith("$"), node.get("pattern"))

    def test_shared_value_syntax(self):
        for definition in ("parameterValues", "bindings"):
            v = validator("common", definition)
            for value in ("D000001", 4, False, {"literal": "direct"}, {"parameter": "n"}, {"expression": "2*n"}):
                v.validate({"p": value})
            for bad in ("R", "D0000001", {"domain": "D000001"}, {"parameter": "n", "literal": "n"}):
                self.assertFalse(v.is_valid({"p": bad}))
        record = load("objects/quaternions/object.yml")
        self.assertEqual(bind_object({"object": record["id"], "bindings": {"R": "D000001"}},
                                     record, {}), {"R": "D000001"})

    def test_every_scalar_type_requires_base_ring(self):
        obj = load("objects/quaternions/object.yml")
        del obj["base_ring"]
        for kind in SCHEMAS["common"]["$defs"]["scalarType"]["enum"]:
            obj["parameters"]["R"]["type"] = kind
            self.assertFalse(validator("object").is_valid(obj))

    def test_operation_is_stated_once(self):
        mul = load("maps/quaternion-multiplication/map.yml")
        self.assertFalse(validator("map").is_valid(dict(mul, operation="multiplication")))
        square = load("maps/quaternion-squaring/map.yml")
        square["definition"]["operation"] = "squaring"
        self.assertFalse(validator("map").is_valid(square))

    def test_disjointness_reviews_match_both_assertions(self):
        from tools.conditions import property_conflicts
        obj = load("objects/affine-quasigroups/object.yml")
        reviews = load("vocabulary/terms.yml")["disjoint_conditions"][obj["slug"]]
        self.assertTrue(property_conflicts(obj))
        self.assertEqual(property_conflicts(obj, reviews=reviews), [])
        self.assertTrue(property_conflicts(obj, reviews=reviews[:-1]))
        changed = deepcopy(reviews)
        changed[0]["fails"][0]["condition"] = "A different hypothesis."
        with self.assertRaisesRegex(ValueError, "Stale disjointness review"):
            property_conflicts(obj, reviews=changed)
        obj["properties"].extend([dict(property="associative", value=v) for v in (True, False)])
        with self.assertRaisesRegex(ValueError, "Conflicting values"):
            property_conflicts(obj, reviews=reviews)

    def test_integer_ranges(self):
        from tools.conditions import overlap
        declarations = {"n": {"type": "positive-integer"}}
        facts = [dict(parameter="n", predicate="at-least", value=2),
                 dict(parameter="n", predicate="less-than", value=3)]
        self.assertTrue(overlap(facts, declarations))
        self.assertFalse(overlap(facts + [dict(parameter="n", predicate="not-equal", value=2)], declarations))

    def test_constant_dependency_classification(self):
        from tools.programs import check_program
        code = dict(inputs=[["x", "y"]], constants={"c": 3},
                    gates=[dict(id="k", op="multiply", args=["c", "c"]),
                           dict(id="v", op="multiply", args=["k", "x"]),
                           dict(id="z", op="multiply", args=["v", "y"])], outputs=["z"])
        self.assertEqual(check_program(code, operations=["multiply"]), {"multiply": 3})
        self.assertEqual(check_program(code, operations=["multiply", "scalar-multiply"]),
                         {"multiply": 1, "scalar-multiply": 2})
        with self.assertRaisesRegex(ValueError, "does not permit multiply"):
            check_program(code, operations=["scalar-multiply"])
        code["gates"][0]["op"] = "scalar-multiply"
        self.assertFalse(validator("straight-line-program").is_valid(code))
