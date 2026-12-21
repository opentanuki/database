"""Offline schema loading, exact definition lookup and local record checks."""

import json
from pathlib import Path

import yaml
from jsonschema import Draft202012Validator, FormatChecker
from referencing import Registry, Resource

from .assessments import assessments, occurrences
from .expressions import evaluate, parse
from .programs import check_program

ROOT = Path(__file__).resolve().parents[1]
SCHEMAS = {
    file.name.removesuffix(".schema.json"): json.loads(file.read_text(encoding="utf-8"))
    for file in (ROOT / "schemas").glob("*.schema.json")
}
REGISTRY = Registry().with_resources(
    (doc["$id"], Resource.from_contents(doc)) for doc in SCHEMAS.values()
)
FORMATS = FormatChecker()


@FORMATS.checks("tanuki-expression", raises=ValueError)
def _formula(source):
    if isinstance(source, str):
        parse(source)
    return True


def validator(kind, definition=None):
    """Resolve relative references from canonical IDs without fetching URLs."""
    uri = SCHEMAS[kind]["$id"]
    if definition:
        uri += "#/$defs/" + definition
    return Draft202012Validator({"$ref": uri}, registry=REGISTRY, format_checker=FORMATS)


def read_definition(kind, reference, root=ROOT):
    """Load the requested model or measure version. Never substitute the latest."""
    if kind not in ("model", "measure"):
        raise ValueError("Expected a model or measure reference")
    validator("common", kind + "Reference").validate(reference)
    key, version = reference["id"], reference["version"]
    if type(version) is not int:
        raise ValueError("Write the version as a positive integer")
    path = Path(root) / (kind + "s") / key / f"v{version}.yml"
    doc = yaml.safe_load(path.read_text(encoding="utf-8"))
    validate(kind, doc)
    if (doc["id"], doc["version"]) != (key, version):
        raise ValueError(f"Definition does not match {path}")
    return doc


def _target_ids(record):
    entries = record.get("targets") or [record["target"]]
    for entry in entries:
        for key in ("result", "algorithm", "circuit", "implementation"):
            if key in entry:
                yield entry[key]


def _check_parameters(kind, record):
    parameters = record["parameters"]
    scalar_types = SCHEMAS["common"]["$defs"]["scalarType"]["enum"]
    base = record.get("base_ring")
    if base and parameters.get(base, {}).get("type") not in scalar_types:
        raise ValueError(f"Declare {base} as a scalar domain parameter")
    scopes = set()
    reviews = list(assessments(record))
    for review in reviews:
        scope = (review.get("domain"), json.dumps(review.get("parameters"), sort_keys=True))
        if scope in scopes:
            raise ValueError("Duplicate complexity assessment scope")
        scopes.add(scope)
        if "domain" in review and not base:
            raise ValueError("An assessment with a domain requires a base ring")
        if base in review.get("parameters", {}):
            raise ValueError("Use domain for the assessed base ring")
    for choice in [*record.get("featured_specializations", []), *reviews]:
        for name, value in choice.get("parameters", {}).items():
            if name not in parameters:
                raise ValueError(f"Unknown specialization parameter {name}")
            if name == base and "domain" in choice:
                raise ValueError("Specify the base ring only once per specialization")
            if parameters[name]["type"] in scalar_types:
                validator("common", "domainId").validate(value)
    spaces = [record] if kind == "object" else [*record["inputs"], record["output"]]
    for space in spaces:
        if "basis" in space and isinstance(space.get("dimension"), (int, float)):
            if len(space["basis"]) != space["dimension"]:
                raise ValueError("Basis length differs from the dimension")
    if kind == "map":
        for occurrence in occurrences(record):
            for value in occurrence.get("bindings", {}).values():
                if isinstance(value, str) and value not in parameters:
                    raise ValueError(f"Undeclared map parameter {value}")
        polynomial = record.get("polynomial", {})
        degrees = polynomial.get("multidegree")
        degree = polynomial.get("degree")
        if degrees:
            if len(degrees) != len(record["inputs"]):
                raise ValueError("Supply one multidegree per input")
            if all(isinstance(n, (int, float)) for n in [degree, *degrees]):
                if not max(degrees) <= degree <= sum(degrees):
                    raise ValueError("Total degree is incompatible with the input degrees")
    for item in record.get("properties", []):
        for fact in item.get("assumptions", []):
            if fact["parameter"] not in parameters:
                raise ValueError(f"Undeclared parameter {fact['parameter']}")


def validate(kind, record):
    """Validate a single record. Cross-file links still need catalogue review."""
    validator(kind).validate(record)
    if "id" in record and record.get("lifecycle", {}).get("replaced_by") == record["id"]:
        raise ValueError("A record cannot replace itself")
    if kind in ("object", "map"):
        _check_parameters(kind, record)
    if kind == "straight-line-program" or (kind == "circuit" and "gates" in record):
        check_program(record)
    if kind == "model" and record.get("division_free"):
        if set(record.get("operations", [])) & {"divide", "inverse"}:
            raise ValueError("A division-free model cannot permit divide or inverse")
    if kind in ("model", "measure") and "polynomial_equalities" in record:
        if "polynomial" not in record.get("map_kinds", ["polynomial"]):
            raise ValueError("Polynomial equality requires support for polynomial maps")
    if kind in ("object", "map", "domain"):
        seen = {}
        for item in record.get("properties", []):
            conditions = tuple(sorted(
                json.dumps(fact, sort_keys=True) for fact in item.get("assumptions", [])
            ))
            key = (item["property"], conditions)
            if seen.setdefault(key, item["value"]) != item["value"]:
                raise ValueError(f"Conflicting values for {key[0]} under identical conditions")
    if kind == "verification":
        targets = list(_target_ids(record))
        if len(set(targets)) != len(targets):
            raise ValueError("Repeated verification target")
        for run in record.get("runs", []):
            if "outcomes" in run and set(run["outcomes"]) != set(targets):
                raise ValueError("Run outcomes must cover exactly the verification targets")


def bind_object(occurrence, construction, parameters):
    """Instantiate one validated object occurrence with concrete parameter values."""
    if occurrence["object"] != construction["id"]:
        raise ValueError("Wrong object for this occurrence")
    bindings = occurrence["bindings"]
    if bindings.keys() != construction["parameters"].keys():
        raise ValueError("Bind exactly the parameters declared by the referenced object")
    result = {}
    scalar_types = SCHEMAS["common"]["$defs"]["scalarType"]["enum"]
    for name, value in bindings.items():
        if isinstance(value, str):
            if value not in parameters:
                raise ValueError(f"Missing value for parameter {value}")
            value = parameters[value]
        elif isinstance(value, dict):
            if "expression" in value:
                value = evaluate(value["expression"], parameters)
            elif "domain" in value:
                value = value["domain"]
            else:
                value = value["literal"]
        if construction["parameters"][name]["type"] in scalar_types:
            validator("common", "domainId").validate(value)
        result[name] = value
    return result
