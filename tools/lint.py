"""Check a complete Open TANUKI catalogue offline with python -m tools.lint."""

import argparse
import csv
import gzip
import hashlib
import itertools
import json
import os
import re
import sys
from graphlib import CycleError, TopologicalSorter
from pathlib import Path

import yaml
from jsonschema import ValidationError

from . import checks, circuits
from .assessments import COLORS, accepted, assessments, associated, check_assessment, status_for
from .catalogue import ROOT, SCHEMAS, _target_ids, validate
from .checks import combine, of_kind, pin, require
from .conditions import property_conflicts
from .equivalences import check as check_equivalences, declarations
from .relationships import realization_links
from .programs import OPERATION_CLASSES, check_program
from .questions import check_question, check_theorem

KINDS = sorted(SCHEMAS.keys() - {"common", "straight-line-program"})
VERSIONED = {"model", "measure"}
# The way check_batch works with a batch from incremental.validate, which checks it before relying on it.
BATCH_PROTOCOL = 2


class Loader(getattr(yaml, "CSafeLoader", yaml.SafeLoader)):
    """Reject duplicate keys before later values can overwrite earlier assertions."""

    def construct_mapping(self, node, deep=False):
        result = {}
        for k, v in node.value:
            key = self.construct_object(k, deep=True)
            require(isinstance(key, str), f"Expected a string key at line {k.start_mark.line + 1}")
            require(key not in result, f"Duplicate key {key} at line {k.start_mark.line + 1}")
            result[key] = self.construct_object(v, deep=deep)
        return result


def load(path):
    raw = path.read_text(encoding="utf-8")
    if path.suffix == ".json":
        def unique(pairs):
            result = dict(pairs)
            require(len(result) == len(pairs), "Duplicate JSON key")
            return result
        data = json.loads(raw, object_pairs_hook=unique)
    else:
        data = yaml.load(raw, Loader=Loader)
    # Reject cyclic aliases, non-finite numbers, dates without quotes and non-JSON scalars.
    json.dumps(data, allow_nan=False)
    return data


def data_files(root):
    """Inventory data files before deciding which records own auxiliary files."""
    for directory, dirs, names in os.walk(root):
        base = Path(directory)
        dirs[:] = sorted(d for d in dirs if d not in {".git", ".venv", "__pycache__", "node_modules"})
        for name in sorted(names):
            path = base / name
            relative = path.relative_to(root)
            if is_data_path(relative):
                yield path


def is_data_path(relative):
    if relative.suffix == ".txt" and relative.parts[0] == "circuits":
        return True
    if relative.suffix.lower() not in {".yaml", ".yml", ".json"}:
        return False
    if relative == Path("vocabulary/terms.yml"):
        return False
    if (relative.parent == Path("schemas") and relative.name.endswith(".schema.json")
            and relative.name.removesuffix(".schema.json") in SCHEMAS):
        return False
    return not (relative.parent == Path(".github/workflows") and relative.suffix in {".yaml", ".yml"})


DIRECTORIES = {kind: kind + "s" for kind in KINDS}
DIRECTORIES.update(family="families", software="software")


def record_type(relative):
    kind = next((k for k, directory in DIRECTORIES.items() if directory == relative.parts[0]), None)
    if kind is None:
        return None
    if (kind in VERSIONED or relative.stem == kind or len(relative.parts) == 2
            or re.fullmatch(r"[A-Z]+[0-9]+", relative.stem)):
        return kind


def check_path(kind, relative, record):
    if kind in VERSIONED:
        expected = Path(kind + "s", record["id"], f"v{record['version']}.yml")
        require(relative == expected, f"Expected the versioned path {expected}")
        return
    names = {record["id"]}
    if "slug" in record:
        names.add(record["slug"])
    label = relative.parent.name if relative.stem == kind else relative.stem
    require(label in names, f"Filename or record directory must match {' or '.join(sorted(names))}")


def apply_defaults(kind, record):
    """Materialize defaults only after validating values supplied by the author."""
    if kind in ("algorithm", "circuit"):
        record.setdefault("review", SCHEMAS[kind]["properties"]["review"]["default"])
    if kind == "question":
        record.setdefault("kind", SCHEMAS[kind]["properties"]["kind"]["default"])
    if kind == "verification" and "sat" in record:
        sat = SCHEMAS[kind]["$defs"]["sat"]["properties"]
        record["sat"].setdefault("expected_result", sat["expected_result"]["default"])


def references(schema, value, doc, path=""):
    """Follow typed references. Plain text containing an identifier is never a link."""
    if "$ref" in schema:
        file, name = schema["$ref"].split("#/$defs/")
        target = SCHEMAS[file.removesuffix(".schema.json")] if file else doc
        if name in ("modelReference", "measureReference"):
            yield path, pin(value), value.get("parameters", {})
            return
        if name.endswith("Id"):
            if path != "id" and isinstance(value, str):
                yield path, value, None
            return
        yield from references(target["$defs"][name], value, target, path)
    if isinstance(value, dict):
        for key, child in value.items():
            field = schema.get("properties", {}).get(key, schema.get("additionalProperties"))
            if isinstance(field, dict):
                yield from references(field, child, doc, f"{path}.{key}" if path else key)
    if isinstance(value, list) and "items" in schema:
        for i, item in enumerate(value):
            yield from references(schema["items"], item, doc, f"{path}[{i}]")
    for branch in schema.get("oneOf", []) + schema.get("anyOf", []):
        if branch.get("$ref", "").endswith("domainId") and not (
                isinstance(value, str) and value.startswith("D")):
            continue
        yield from references(branch, value, doc, path)


def check_links(kind, record, records):
    schema = SCHEMAS[kind]
    owner = records[record["algorithm"]] if "algorithm" in record else record
    if "map" in owner:
        names = records[owner["map"]]["parameters"] | owner.get("options", {})
    else:
        names = record.get("parameters", {})
    for path, key, parameters in references(schema, record, schema):
        if path == "lifecycle.replaced_by" and kind in VERSIONED:
            require(any(isinstance(k, tuple) and k[0] == key for k in records), f"{path} missing {key}")
        else:
            require(key in records, f"{path} refers to missing record {key}")
        if parameters is not None:
            checks.choices(parameters, records[key].get("parameters", {}), records, names)
    for item in record.get("evidence", []):
        if "verification" in item:
            target = records[item["verification"]]
            require(record["id"] in set(_target_ids(target)),
                    f"{target['id']} does not verify {record['id']}")


def local_file(path, relative):
    file = (path.parent / relative).resolve()
    checks.note(("file", str(file)))
    require(file.is_relative_to(path.parent.resolve()) and file.is_file(), f"Missing or unsafe file {relative}")
    return file


def attachments(record, path):
    for entry in (record, record.get("definition", {}), record.get("construction", {}),
                  record.get("source", {})):
        if isinstance(entry, dict) and "file" in entry:
            yield local_file(path, entry["file"])
    for spec in record.get("featured_specializations", []):
        if "article" in spec:
            yield local_file(path, spec["article"])


def program(entry, path):
    """The straight-line program that defines a polynomial or rational map, from its separate file."""
    code = load(local_file(path, entry["file"]))
    validate("straight-line-program", code)
    return code


def circuit_program(record, path):
    """Parse a circuit's program file, naming the file in any error."""
    file = local_file(path, record["file"])
    try:
        return circuits.parse(file.read_text(encoding="utf-8"))
    except (circuits.CircuitError, UnicodeDecodeError) as error:
        raise ValueError(f"{record['file']}: {error}") from None


def circuit_rule(record, call, *args):
    try:
        return call(*args)
    except circuits.CircuitError as error:
        raise ValueError(f"{record['file']}: {error}") from None


def map_reference(mapping, context):
    """The polynomials of a map defined by a division-free straight-line program, or None for any other definition."""
    definition = mapping["definition"]
    if definition["type"] != "straight-line-program" or mapping["kind"] == "rational":
        return None
    if mapping.get("polynomial", {}).get("equality") == "pointwise":
        return None
    path = context["sources"][mapping["id"]][1]
    try:
        if mapping["id"] in context.get("trusted", ()):
            return circuits.evaluate_slp(load(local_file(path, definition["file"])))
        return circuits.evaluate_slp(program(definition, path))
    except circuits.TooLarge:
        return None


def check_page(kind, record, records, path):
    params = record.get("parameters", {})
    for fact in record.get("properties", []):
        checks.assumptions(fact.get("assumptions", []), params, {}, records)
    for item in record.get("relationships", []):
        if "bindings" in item:
            checks.bindings(item, records[item[kind]], params, records)
        checks.assumptions(item.get("assumptions", []), params, {}, records)
    if kind == "domain":
        for field in ("cardinality", "characteristic"):
            n = checks.number(record.get(field), params)
            if n is not None:
                require(n.denominator == 1 and n >= int(field == "cardinality"), f"Invalid {field}")
        if "modulus" in record:
            # the modulus presents the field: monic, irreducible modulo the characteristic, of the right degree
            try:
                found = circuits.finite_field(record.get("characteristic"), record["modulus"])
            except circuits.CircuitError as error:
                raise ValueError(f"modulus: {error}") from None
            require(record.get("kind") == "individual" and record.get("type") == "finite-field"
                    and record.get("cardinality") == found.characteristic ** found.degree,
                    "A modulus presents an individual finite field with p^n elements by a polynomial of degree n")
        return
    for spec in [*record.get("featured_specializations", []), *assessments(record)]:
        checks.choices(spec.get("parameters", {}), params, records)
    for review in assessments(record):
        check_assessment(record, review, records)
    if kind == "object":
        checks.dimension(record, params)
        check_characters(record, records)
        for key in record.get("featured_maps", []):
            require(associated(record, records[key]), f"Unrelated featured map {key}")
        return
    sizes = checks.dimensions(record, records)
    definition = record["definition"]
    if "object" in definition:
        checks.bindings(definition, records[definition["object"]], params, records)
    for key in record.get("featured_algorithms", []):
        require(records[key]["map"] == record["id"], f"Unrelated featured algorithm {key}")
    poly = record.get("polynomial", {})
    for value in [poly.get("degree"), *poly.get("multidegree", [])]:
        n = checks.number(value, params)
        require(n is None or n >= 0 and n.denominator == 1, "Degree must be a nonnegative integer")
    if definition["type"] == "straight-line-program":
        # only a rational map may be defined by a program that divides
        check_program(program(definition, path), sizes, division_free=record["kind"] != "rational")


def check_definition(kind, record, records):
    # Conditions on the map's parameters can be checked only at a use of this rule.
    declarations = record.get("parameters", {})
    facts = [f for f in record.get("assumptions", []) if f["parameter"] in declarations]
    checks.assumptions(facts, declarations, {}, records)
    if kind == "measure":
        if record.get("aggregation_rule") == "weighted-sum":
            require("components" not in record, "Use weighted-sum on scalar component measures")
        for model in record.get("models", []):
            checks.cost_rules(record, records[pin(model)], model)
        for item in record.get("components", {}).values():
            component = records[pin(item["measure"])]
            require("components" not in component, "A Pareto component must be scalar")
        for cost in record.get("costs", {}).values():
            n = checks.number(cost, record.get("parameters", {}))
            require(n is None or n >= 0, "Negative operation cost")


def check_claim(kind, record, mapping, fixed, records):
    checks.cost(record, mapping, records, fixed, mapping["parameters"])
    if kind == "problem":
        for key in record.get("assessment", {}).get("based_on", []):
            result = records[key]
            require(accepted(result) and any(link["problem"] == record["id"] for link in result.get("problems", [])),
                    f"{key} is not accepted evidence for {record['id']}")
        return
    seen = set()
    for link in record.get("problems", []):
        key = link["problem"]
        require(key not in seen, f"Repeated problem link {key}")
        seen.add(key)
        checks.result_link(record, link, records[key], records)
    value = record.get("value")
    points = value.get("points", [value]) if isinstance(value, dict) else []
    for source in [record, *points]:
        for key in source.get("algorithms", []):
            require(key in records, f"Missing algorithm {key}")
            algorithm = records[key]
            require(algorithm["map"] == mapping["id"], f"{key} computes a different map")
            combine(fixed, checks.scope(algorithm, mapping, records))


def check_realization(kind, record, algorithm, mapping, fixed, records, path, context=None):
    options = algorithm.get("options", {})
    names = mapping["parameters"] | options
    if kind != "algorithm":
        checks.choices(record.get("options", {}), options, records, names)
    if kind == "implementation":
        configurable = set(record.get("configurable_options", []))
        require(configurable <= options.keys(), "Undeclared configurable option")
        require(not configurable.intersection(record.get("options", {})), "Option is both fixed and configurable")
        if "circuit" in record:
            circuit = records[record["circuit"]]
            require(circuit["algorithm"] == algorithm["id"], "Implementation and circuit use different algorithms")
            combine(fixed, checks.scope(circuit, mapping, records))
            combine(record.get("options", {}), circuit.get("options", {}))
        return
    sizes = checks.dimensions(mapping, records, fixed)
    if kind == "algorithm":
        basis = algorithm.get("basis", {})
        if "inputs" in basis:
            require(len(basis["inputs"]) == len(sizes) - 1, "Incorrect number of input bases")
            for labels, size in zip(basis["inputs"], sizes):
                require(size is None or len(labels) == size, "Input basis has wrong length")
        if "output" in basis:
            require(sizes[-1] is None or len(basis["output"]) == sizes[-1], "Output basis has wrong length")
        for key in algorithm.get("featured_implementations", []):
            require(records[key]["algorithm"] == algorithm["id"], f"Unrelated implementation {key}")
        for link in algorithm.get("relationships", []):
            checks.assumptions(link.get("assumptions", []), mapping["parameters"] | options, fixed, records)
            if "bindings" in link:
                target = records[records[link["algorithm"]]["map"]]
                checks.bindings(link, target, mapping["parameters"], records)
    for entry in record.get("costs", []):
        selected = combine(fixed, checks.scope(entry, mapping, records))
        checks.choices(entry.get("options", {}), options, records, names)
        if kind == "circuit":
            combine(record.get("options", {}), entry.get("options", {}))
        checks.assumptions(entry.get("assumptions", []), names, selected, records)
        checks.cost(entry, mapping, records, selected, names)
    if kind != "circuit":
        return
    code = circuit_program(record, path)
    analysis = circuits.analyze(code)
    circuit_rule(record, circuits.check_shape, code, sizes)
    circuit_rule(record, circuits.check_fused_tag, code, record["fused_multiply_add"])
    # a field line must name the finite field that the circuit's instance fixes for the base ring, by its domain
    # identifier, by an equals-domain assumption, or as GFq, the individual finite field with q elements
    scalars = fixed.get(mapping["base_ring"]) or next(
        (fact.get("domain") for fact in [*record.get("assumptions", []), *algorithm.get("assumptions", [])]
         if fact.get("parameter") == mapping["base_ring"] and fact.get("predicate") == "equals-domain"), None)
    if isinstance(scalars, str) and re.fullmatch(r"GF[0-9]+", scalars):
        scalars = next((key for key, item in of_kind(records, "D")
                        if isinstance(item, dict)
                        and item.get("type") == "finite-field" and item.get("kind") == "individual"
                        and item.get("cardinality") == int(scalars[2:])), None)
    circuit_rule(record, circuits.check_field, code, records.get(scalars) if isinstance(scalars, str) else None)
    domain = record_polynomials(record, code, "input_domain", "equations", "equation")
    hypotheses = record_polynomials(record, code, "nonvanishing", "polynomials", "polynomial")
    if circuits.divides(code):
        require(hypotheses, f"{record['file']}: the program divides, so the record needs a nonvanishing hypothesis")
    else:
        require(not hypotheses, f"{record['file']}: the program divides by no wire, so the record states no "
                                "nonvanishing hypothesis")
    base = mapping["base_ring"]
    facts = [*record.get("assumptions", []), *algorithm.get("assumptions", [])]
    fractions = [c for poly in [*domain, *hypotheses] for c in poly.values()]
    found = circuits.denominators(code) | {c.denominator for c in fractions if c.denominator != 1}
    primes = set().union(*map(circuits.prime_factors, found))
    checks.invertible_primes(primes, facts, base, fixed.get(base), records)
    for entry in [record, *record.get("costs", [])]:
        if "model" not in entry:
            continue
        model = records[pin(entry["model"])]
        current = combine(fixed, checks.scope(entry, mapping, records))
        checks.compatible(model, mapping, current.get(base), records)
        circuit_rule(record, circuits.check_shape, code, checks.dimensions(mapping, records, current))
        circuit_rule(record, circuits.conforms, code, analysis, model, domain)
        if "measure" in entry:
            measure = records[pin(entry["measure"])]
            value = circuit_rule(record, circuits.cost, code, analysis, model, measure, lambda ref: records[pin(ref)],
                                 domain)
            checks.circuit_claim(entry, value, current, record.get("options", {}))
    if context is None:
        return
    try:
        wires = circuit_rule(record, circuits.rational_values, code)
        constants = circuit_rule(record, circuits.check_divisors, code, wires, hypotheses, domain)
    except circuits.TooLarge:
        return
    # dividing by c times the hypothesis polynomials also divides by the primes of c
    checks.invertible_primes(constants, facts, base, fixed.get(base), records,
                             f"{record['file']}: a divisor has the constant factor")
    outputs = [wires[name] for name in code.outputs]
    modulus = checks.characteristic(facts, base, fixed.get(base), records)
    reference = map_reference(mapping, context)
    if reference is not None:
        if len(reference) != len(outputs):
            raise ValueError(f"{record['file']}: the map's program has {len(reference)} outputs")
        try:
            wrong = circuits.disagreements(outputs, [(poly, circuits.ONE) for poly in reference], modulus, domain,
                                           code.outputs)
        except circuits.TooLarge:
            wrong = []
        require(not wrong, f"{record['file']}: the outputs {', '.join(wrong)} differ from the map's definition")
    # circuits over different scalar domains are compared through their characteristics
    values = {k: v for k, v in fixed.items() if k != base}
    context["circuits"][record["id"]] = dict(map=mapping["id"], outputs=outputs, modulus=modulus, names=code.outputs,
                                             domain=domain, parameters=json.dumps(values, sort_keys=True, default=str))


def record_polynomials(record, code, field, key, kind):
    """The polynomials that a circuit record states in a field, such as the equations of its input domain, written in
    the input names of its circuit file."""
    texts = record.get(field, {}).get(key, [])
    try:
        return circuits.record_polynomials(code, texts, kind)
    except circuits.CircuitError as error:
        raise ValueError(f"{field}: {error}") from None


def formalized(record):
    """Whether a record's evidence cites a formalization, such as the generated Lean proof of a circuit."""
    return any(item["role"] == "formalization" for item in record.get("evidence", []))


def circuit_agreement(found, peers=()):
    """Every two circuits for the same map and parameters compute the same rational functions over a common
    characteristic, wherever the equations of both input domains hold.

    Each circuit in found is compared with every circuit of its group, and the peers, which already agree with one
    another, only with circuits in found. As in one pass in identifier order, a disagreement is reported on the later
    circuit of a pair, against the first earlier circuit of its group that it disagrees with."""
    groups = {}
    for b, y in peers:
        groups.setdefault((y["map"], y["parameters"]), {})[b] = y
    for a, x in found.items():
        groups.setdefault((x["map"], x["parameters"]), {})[a] = x
    errors = {}
    for group in groups.values():
        order = sorted(group)
        for i, a in enumerate(order):
            x = group[a]
            for b in order[:i]:
                y = group[b]
                if a not in found and b not in found or len(x["outputs"]) != len(y["outputs"]):
                    continue
                moduli = {x["modulus"], y["modulus"]} - {0}
                if len(moduli) > 1:
                    continue
                modulus = moduli.pop() if moduli else 0
                try:
                    wrong = circuits.disagreements(x["outputs"], y["outputs"], modulus, [*x["domain"], *y["domain"]],
                                                   x["names"])
                except ValueError:
                    # a coefficient of one circuit divides by the other's characteristic, or the comparison is too large
                    continue
                if wrong:
                    errors[a] = f"The outputs {', '.join(wrong)} differ from those of {b}, which computes the same map"
                    break
    return {a: errors[a] for a in sorted(errors)}


def check_census(census, records, path):
    """Match a census table to its record: digest, header, row count, and distinct codes."""
    # a census of finite rings measures each row over its own prime ring and names no domain
    if census["field"] != "prime-ring":
        domain = records[census["domain"]]
        require(domain.get("cardinality") == census["field"],
                f"Census over F_{census['field']} names a domain with {domain.get('cardinality')} elements")
    local_file(path, census["generator"])
    table = local_file(path, census["table"])
    require(hashlib.sha256(table.read_bytes()).hexdigest() == census["sha256"], f"{census['table']} does not match its sha256")
    require(census["key"] in census["columns"], f"Key column {census['key']} is not described")
    with gzip.open(table, "rt", encoding="utf-8", newline="") as handle:
        reader = csv.reader(handle)
        header = next(reader, [])
        require(sorted(header) == sorted(census["columns"]), f"{census['table']} has columns {', '.join(header)}")
        position = header.index(census["key"])
        codes, count = set(), 0
        for row in reader:
            require(len(row) == len(header), f"{census['table']} has a malformed row {count + 2}")
            codes.add(row[position])
            count += 1
    require(count == census["members"], f"{census['table']} has {count} rows, not {census['members']}")
    require(len(codes) == count, f"{census['table']} repeats a code")


# small admissible values of each kind of integer parameter, for testing formulas that depend on them
SAMPLES = {"positive-integer": range(1, 13), "dimension": range(1, 13), "nonnegative-integer": range(0, 13),
           "integer": range(-4, 13), "prime": (2, 3, 5, 7, 11, 13), "odd-prime": (3, 5, 7, 11, 13),
           "prime-power": (2, 3, 4, 5, 7, 8, 9, 11, 13, 16)}


def holds(fact, values):
    """Whether a numerical assumption holds at given parameter values, or None when it cannot be decided."""
    if fact["parameter"] not in values:
        return None
    x, op, v = values[fact["parameter"]], fact["predicate"], fact.get("value")
    if op in ("positive", "nonzero", "prime"):
        return {"positive": x > 0, "nonzero": x != 0, "prime": x > 1 and all(x % d for d in range(2, int(x**0.5) + 1))}[op]
    if type(v) is not int:
        return None
    tests = {"equal": x == v, "not-equal": x != v, "less-than": x < v, "at-most": x <= v, "greater-than": x > v,
             "at-least": x >= v}
    if op == "congruent":
        return x % fact["modulus"] == v
    return tests.get(op)


def character_sums(entry, order, params, values, where):
    """The class number counts the characters, and the squares of the degrees add up to the order."""
    def count(value):
        n = checks.number(value, params, values)
        require(n is not None and n.denominator == 1 and n >= 0, f"{where}: {value} is not a nonnegative integer")
        return int(n)
    pairs = [(count(d["degree"]), count(d["multiplicity"])) for d in entry["degrees"]]
    require(sum(m for _, m in pairs) == count(entry["class_number"]),
            f"{where}: the multiplicities do not add up to the class number")
    require(sum(m * d * d for d, m in pairs) == count(order), f"{where}: the squared degrees do not add up to the order")


def check_characters(record, records):
    """Character data of a finite group: its conditions are valid, and at small parameter values where they hold,
    and at every listed member, the degrees account for the order and the class number."""
    params, order = record.get("parameters", {}), record.get("order")
    for case in record.get("characters", []):
        facts = case.get("assumptions", [])
        checks.assumptions(facts, params, {}, records)
        require(order is not None, "Character data needs the order of the group")
        if "class_number" in case:
            names = sorted(params)
            kinds = [SAMPLES.get(params[n]["type"]) for n in names]
            tested = 0
            if all(kinds):
                for point in itertools.product(*kinds):
                    values = dict(zip(names, point))
                    decided = [holds(f, values) for f in facts]
                    if None in decided or not all(decided):
                        continue
                    character_sums(case, order, params, values, f"characters at {values}")
                    tested += 1
                    if tested == 60:
                        break
        for member in case.get("values", []):
            values = member["parameters"]
            require(all(holds(f, values) is not False for f in facts), f"{values} does not satisfy the entry's conditions")
            character_sums(member, order, params, values, f"characters at {values}")


def check_record(kind, record, records, path, context=None):
    check_links(kind, record, records)
    checks.check_external(record, records)
    if kind == "family":
        fields = [census["field"] for census in record.get("censuses", [])]
        require(len(fields) == len(set(fields)), "A family has at most one census for each field")
        for census in record.get("censuses", []):
            check_census(census, records, path)
        return
    if kind == "question":
        check_question(record)
        return
    if kind == "theorem":
        check_theorem(record, records)
        return
    if kind == "software":
        checks.check_software(record, records)
    elif kind == "kernel":
        checks.check_kernel(record, records)
    elif kind in ("map", "object", "domain"):
        check_page(kind, record, records, path)
    elif kind in VERSIONED:
        check_definition(kind, record, records)
    elif kind in ("problem", "result", "benchmark", "algorithm", "implementation", "circuit"):
        algorithm = records[record["algorithm"]] if "algorithm" in record else record
        mapping = records[algorithm["map"]]
        fixed = combine(checks.scope(algorithm, mapping, records), checks.scope(record, mapping, records))
        params = mapping["parameters"]
        if kind in ("implementation", "circuit", "algorithm"):
            params = params | algorithm.get("options", {})
        for name in ("model", "measure"):
            if name in record:
                params = params | records[pin(record[name])].get("parameters", {})
        facts = list(record.get("assumptions", []))
        if algorithm is not record:
            facts.extend(algorithm.get("assumptions", []))
        checks.assumptions(facts, params, fixed, records)
        if kind in ("problem", "result"):
            check_claim(kind, record, mapping, fixed, records)
        elif kind == "benchmark":
            checks.benchmark(record, records, mapping, fixed)
        else:
            check_realization(kind, record, algorithm, mapping, fixed, records, path, context)


def vocabulary(kind, record, terms):
    for field, values in (
        ("tags", record.get("tags", [])),
        ("properties", [p["property"] for p in record.get("properties", [])]),
        ("relationships", [r["type"] for r in record.get("relationships", [])]),
        ("construction_types", [record["construction"]["type"]] if kind == "object" else []),
        ("operations", record.get("operations", [])),
        ("identifier_types", record.get("identifiers", {})),
    ):
        if field == "operations":
            known = set(terms["gate_operations"]) | set(terms["operation_classes"])
        else:
            known = set(terms[field])
        if field == "relationships":
            known.update(terms[field].values())
        for term in sorted(set(values) - known):
            yield f"Unregistered {field} term {term}"


def problem_scope(record):
    fields = ("map", "domain", "parameters", "model", "measure", "constraints", "assumptions", "asymptotic")
    return json.dumps({k: record[k] for k in fields if k in record}, sort_keys=True)


def error_text(error):
    if isinstance(error, ValidationError):
        return f"{error.json_path} {error.message}"
    if isinstance(error, KeyError):
        return f"Missing reference or field {error}"
    return str(error)


ERRORS = (ValidationError, ValueError, KeyError, TypeError, OSError, yaml.YAMLError, RecursionError)


def lint(root=ROOT, *, cache=None, full=False):
    """Use the shared checkpoint for this checkout. Isolated fixtures default to an audit."""
    from .incremental import default_cache, validate as validate_batch
    if cache is None and Path(root).resolve() != ROOT:
        return check_batch(root)
    batch = validate_batch(root, cache or default_cache(ROOT), full=full)
    return batch.records, batch.errors, batch.warnings


def scope_key(scope):
    """The read that stands for the open problems with one scope, which the warnings about unlinked results use."""
    return "scope", hashlib.sha256(scope.encode()).hexdigest()[:24]


def offers(kind, key, record):
    """What a record offers to the checks of other records: its identifier, its place in a pass over its kind or
    over every record, and for an open problem, its scope."""
    found = {key, ("scan", checks.prefix(key)), ("scan", "*")}
    if kind == "problem" and record.get("lifecycle", {}).get("status", "active") == "active":
        found.add(scope_key(problem_scope(record)))
    return found


def edges(kind, record):
    """The edges that a record adds to each graph that must stay acyclic."""
    found = {}
    if kind in ("result", "verification"):
        found["dependencies"] = record.get("dependencies", [])
    if kind == "result":
        found["supersedes"] = record.get("supersedes", [])
    if kind == "family" and "parent" in record:
        found["parents"] = [record["parent"]]
    if kind == "measure":
        found["components"] = [pin(v["measure"]) for v in record.get("components", {}).values()]
    if "replaced_by" in record.get("lifecycle", {}):
        found["replacements"] = [record["lifecycle"]["replaced_by"]]
    return found


def has_edges(kind, record):
    """Whether a record adds an edge to a graph that must stay acyclic, or is too malformed to tell."""
    try:
        return any(edges(kind, record).values())
    except ERRORS:
        return True


def path_order(path):
    """A sort key that orders paths as pathlib does, part by part."""
    return str(path).replace("/", "\x01")


def check_batch(root, *, batch=None):
    """Validate the records that a batch names against the combined index. Without a baseline every record is new.

    A baseline from incremental.validate holds the records of the last validated catalogue. The batch first reloads
    the files that changed since then, and then every unchanged record whose last check read something that changed:
    the identifier of a record that was added, changed or deleted, a kind of record that the check passed over, the
    open problems of one scope, or a file. Only the records loaded in this run are checked, and errors and warnings
    come out in the order of a complete audit."""
    root = Path(root).resolve()
    from .incremental import Batch
    if batch is None:
        batch = Batch()
    elif batch.previous and not hasattr(batch, "readers"):
        # A batch of an older incremental module cannot say which checks a change affects, so audit everything,
        # which that module then stores as a new baseline.
        batch.previous, batch.paths, batch.warnings = "", None, []
        for table in (batch.records, batch.sources, batch.evaluations, batch.added):
            table.clear()
    for name, empty in (("notes", dict), ("reads", dict), ("evicted", set), ("changes", set)):
        if not hasattr(batch, name):
            setattr(batch, name, empty())
    batch.escalate = False
    records, sources, notes, reads = batch.records, batch.sources, batch.notes, batch.reads
    errors, failures = [], []
    auxiliary, claimed, loaded = set(), set(), set()
    gone = batch.evict({root / p for p in batch.changes}) if batch.previous else {}
    slugs = {}
    for k, row in dict.items(records):
        if "slug" in row:
            slugs.setdefault((sources[k][0], row["slug"]), (row["id"], sources[k][1]))

    def load_files(paths):
        for path in sorted(paths):
            relative = path.relative_to(root)
            kind = record_type(relative) if path.suffix != ".txt" else None
            if not kind:
                auxiliary.add(path)
                continue
            loaded.add(path)
            try:
                require(path.resolve().is_relative_to(root), "Record points outside the catalogue")
                record = load(path)
                validate(kind, record)
                apply_defaults(kind, record)
                key = record["id"]
                if kind in VERSIONED:
                    require(type(record["version"]) is int, "Use an integer version")
                    key = pin(record)
                # A complete audit reports a duplicate on the later file, which may be an unchanged one.
                if dict.__contains__(records, key) and sources[key][1] not in loaded and sources[key][1] > path:
                    batch.escalate = True
                require(not dict.__contains__(records, key), f"Duplicate record {key}")
                if "slug" in record:
                    owner, place = slugs.setdefault((kind, record["slug"]), (record["id"], path))
                    if owner != record["id"] and place not in loaded and place > path:
                        batch.escalate = True
                    require(owner == record["id"], f"Duplicate slug {record['slug']}")
                records[key], sources[key] = record, (kind, path)
                batch.added.add(key)
                seen = reads[key] = set()
                check_path(kind, relative, record)
                token = checks.READS.set(seen)
                try:
                    for file in attachments(record, path):
                        claimed.add(file)
                        seen.add(("claim", str(file)))
                finally:
                    checks.READS.reset(token)
            except ERRORS as error:
                failures.append((path, f"{relative} — {error_text(error)}"))

    load_files(data_files(root) if batch.paths is None else
               (p for p in batch.paths if is_data_path(p.relative_to(root))))
    if batch.escalate:
        return records, errors, []
    if batch.previous:
        after = {k: (sources[k][0], sources[k][1], records[k]) for k in batch.added}
        touched = {("file", str(root / p)) for p in batch.changes}
        for key in gone.keys() | after.keys():
            old, new = gone.get(key), after.get(key)
            if old and new and old[:2] == new[:2] and json.dumps(old[2]) == json.dumps(new[2]):
                continue
            for kind, _, record in filter(None, (old, new)):
                touched |= offers(kind, key, record)
        stale = {sources[k][1] for k in batch.readers(touched, root)
                 if dict.__contains__(sources, k) and k not in batch.added}
        gone.update(batch.evict(stale))
        load_files(stale)
        if batch.added:
            order = sorted(dict.items(records), key=lambda item: path_order(sources[item[0]][1]))
            dict.clear(records)
            dict.update(records, order)
        # an attachment loses its owner when the owner changes or goes
        for path in batch.claims(gone, root) - auxiliary:
            relative = path.relative_to(root)
            if path.is_file() and is_data_path(relative) and (path.suffix == ".txt" or not record_type(relative)):
                auxiliary.add(path)
    errors.extend(message for _, message in sorted(failures, key=lambda item: item[0]))
    unclaimed = [path for path in sorted(auxiliary) if path.resolve() not in claimed]
    for path in batch.unclaimed(unclaimed, root) if batch.previous else unclaimed:
        errors.append(f"{path.relative_to(root)} — Unrecognized data file or unreferenced attachment")
    if not records:
        errors.append("No catalogue records found")
    questions = {}
    for key, item in dict.items(records):
        if sources[key][0] == "problem" and item.get("lifecycle", {}).get("status", "active") == "active":
            questions.setdefault(problem_scope(item), set()).add(key)
    try:
        terms = load((root if (root / "vocabulary/terms.yml").is_file() else ROOT) / "vocabulary/terms.yml")
        reviews = terms.get("disjoint_conditions", {})
        require(isinstance(reviews, dict), "Expected disjoint conditions grouped by object slug")
        if (root / "vocabulary/terms.yml").is_file():
            for slug in reviews:
                require(("object", slug) in slugs, f"Disjointness review for unknown object {slug}")
        if not batch.previous:
            for name, definition in (("parameter_types", "parameterType"), ("scalar_types", "scalarType")):
                require(terms[name] == SCHEMAS["common"]["$defs"][definition]["enum"], f"Outdated {name}")
            gates = SCHEMAS["straight-line-program"]["$defs"]["gate"]["properties"]["op"]["enum"]
            require(sorted(terms["gate_operations"]) == sorted(gates), "Outdated gate_operations")
            require(sorted(terms["operation_classes"]) == sorted(OPERATION_CLASSES), "Outdated operation_classes")
            predicates = SCHEMAS["common"]["$defs"]["assumption"]["properties"]["predicate"]["enum"]
            require(terms["predicates"] == predicates, "Outdated predicates")
    except ERRORS as error:
        errors.append(f"vocabulary/terms.yml — {error_text(error)}")
        terms = None
    context = {"sources": sources, "circuits": batch.evaluations, "trusted": dict.keys(records) - batch.added}
    fresh = sorted(batch.added, key=lambda k: sources[k][1])
    found = {}
    for key in fresh:
        record = records[key]
        kind, path = sources[key]
        relative = path.relative_to(root)
        own = notes[key] = []
        token = checks.READS.set(reads.setdefault(key, set()))
        try:
            if kind == "map":
                try:
                    found[key] = list(declarations(key, record, records))
                except ERRORS as error:
                    errors.append(f"{relative} — {error_text(error)}")
            if kind == "result":
                scope = problem_scope(record)
                checks.note(scope_key(scope))
                linked = {link["problem"] for link in record.get("problems", [])}
                for candidate in sorted(questions.get(scope, set()) - linked):
                    own.append(f"{relative} — Review possible link to {candidate} with identical scope")
            if terms:
                own.extend(f"{relative} — {msg}" for msg in vocabulary(kind, record, terms))
            check_record(kind, record, records, path, context)
            if kind == "circuit" and not formalized(record):
                own.append(f"{relative} — No formalization in evidence; cite the generated Lean proof "
                           "that the circuit computes its map")
            if kind == "kernel" and "revision" not in record["source"]:
                own.append(f"{relative} — No source revision; add the commit of opentanuki/kernels "
                           "that contains the routine")
            if kind in ("map", "domain", "object"):
                reviews = (terms or {}).get("disjoint_conditions", {}) if kind == "object" else {}
                own.extend(f"{relative} — {msg}" for msg in
                           property_conflicts(record, records, reviews.get(record["slug"], [])))
        except ERRORS as error:
            errors.append(f"{relative} — {error_text(error)}")
        finally:
            checks.READS.reset(token)
    for key, message in circuit_agreement(batch.evaluations, batch.peers(batch.evaluations)).items():
        errors.append(f"{sources[key][1].relative_to(root)} — {message}")
    if found or any(checks.prefix(k) == "M" for k in batch.evicted):
        for key, message in check_equivalences(records, found=found):
            errors.append(f"{sources[key][1].relative_to(root)} — {message}")
    # Removing or keeping edges cannot close a cycle, so only new edges call for a look at the whole graphs.
    if not batch.previous or any(has_edges(sources[k][0], records[k]) for k in fresh):
        graphs = {"dependencies": {}, "supersedes": {}, "replacements": {}, "components": {}, "parents": {}}
        for key, record in dict.items(records):
            try:
                for name, targets in edges(sources[key][0], record).items():
                    if name == "replacements":
                        graphs[name].setdefault(record["id"], set()).update(targets)
                    else:
                        graphs[name][key] = targets
            except ERRORS as error:
                errors.append(f"{sources[key][1].relative_to(root)} — {error_text(error)}")
        for name, graph in graphs.items():
            try:
                TopologicalSorter(graph).prepare()
            except CycleError as error:
                errors.append(f"Cycle in {name} — {error.args[1]}")
    featured = [key for key, item in dict.items(records) if sources[key][0] in ("object", "map")
                and (item.get("featured_software") or item.get("featured_kernels"))]
    if not errors and featured and (batch.added or batch.evicted):
        links = realization_links(records)
        for key in featured:
            for field in ("software", "kernels"):
                for target in records[key].get("featured_" + field, []):
                    if target not in links.get(key, {}).get(field, []):
                        errors.append(f"{sources[key][1].relative_to(root)} — Unrelated featured {field} entry {target}")
    warnings = [message for key in dict.keys(records) for message in notes.get(key, ())]
    return records, errors, warnings


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", nargs="?", type=Path, default=ROOT)
    parser.add_argument("--strict", action="store_true", help="Fail on warnings as well as errors.")
    display = parser.add_mutually_exclusive_group()
    display.add_argument("--links", metavar="ID", help="Print the computational links for a record as JSON.")
    display.add_argument("--status", action="store_true", help="Show object and map overview colors after validation.")
    from .incremental import default_cache, validate as check_batch
    parser.add_argument("--cache", type=Path, help="Private validation checkpoint outside the checkout")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--full", action="store_true", help="Audit the entire catalogue and refresh the checkpoint")
    mode.add_argument("--append-only", action="store_true", help="Fail instead of falling back to a full audit")
    args = parser.parse_args()
    try:
        batch = check_batch(args.root, args.cache or default_cache(args.root), full=args.full,
                            strict=args.strict, append_only=args.append_only)
    except ValueError as exc:
        parser.error(str(exc))
    records, errors, warnings = batch.records, batch.errors, batch.warnings
    if os.environ.get("GITHUB_OUTPUT"):
        data_only = batch.previous and all(
            path.split("/")[0] in DIRECTORIES.values() for path in getattr(batch, "changes", ()))
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
            print(f"data_only={str(bool(data_only)).lower()}", file=output)
            print(f"checkpoint={'saved' if getattr(batch, 'saved', False) else 'kept'}", file=output)
    print(f"Validated {len(batch.added)} records, reused {len(records) - len(batch.added)}", file=sys.stderr)
    for label, messages in [("error", errors), ("warning", warnings)]:
        for msg in messages:
            print(f"{label}: {msg}", file=sys.stderr)
    print(f"{len(records)} records, {len(errors)} errors, {len(warnings)} warnings",
          file=sys.stderr if args.links else sys.stdout)
    if args.links and not errors:
        if args.links not in records:
            parser.error(f"Unknown record {args.links}")
        print(json.dumps(realization_links(records).get(args.links, {}), indent=2, sort_keys=True))
    if args.status and not errors:
        for key, item in records.items():
            if isinstance(key, str) and key[0] in ("M", "O"):
                status = status_for(item, records, validated=True)
                scope = item.get("complexity_assessment", {})
                limits = {k: scope[k] for k in ("domain", "parameters") if k in scope}
                suffix = f" {json.dumps(limits)}" if limits else ""
                print(f"{key} {item['name']} — {COLORS[status] or 'unrated'} ({status}){suffix}")
    return int(bool(errors or (args.strict and warnings)))


if __name__ == "__main__":
    sys.exit(main())
