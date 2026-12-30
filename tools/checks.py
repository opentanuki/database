"""Consistency rules that require the definitions referenced by a catalogue record."""

from contextvars import ContextVar
from fractions import Fraction
from math import gcd
import re

from .catalogue import SCHEMAS, _target_ids, validator
from .expressions import UnsupportedValue, evaluate, parse
from .values import bind_parameters, parameter_name, substitute, variables

SCALARS = SCHEMAS["common"]["$defs"]["scalarType"]["enum"]
INTEGERS = {"integer", "positive-integer", "nonnegative-integer", "dimension",
            "prime", "prime-power", "odd-prime"}

# What the check running now has read, as a set, or None when nothing is being noted. An entry is a record
# identifier, ("scan", letters) for a pass over one kind of record, ("scan", "*") for a pass over all of them,
# ("file", path) for a file, or another pair that lint adds.
READS = ContextVar("reads", default=None)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pin(reference):
    return reference["id"], reference["version"]


def note(item):
    """Note that the running check read something, when a caller is noting reads."""
    seen = READS.get()
    if seen is not None:
        seen.add(item)


def prefix(key):
    """The capital letters that name the kind of an identifier, such as V for V000001 and MOD for a model version."""
    text = key[0] if isinstance(key, tuple) and key else key
    return re.match(r"[A-Z]*", text).group() if isinstance(text, str) else ""


class RecordIndex(dict):
    """Records by identifier, which note in READS every identifier that a check looks up, whether or not it is
    present. A pass over every record notes ("scan", "*"), and of_kind() notes a pass over one kind instead, so a
    later change to the catalogue can tell which checks it affects."""

    def __getitem__(self, key):
        seen = READS.get()
        if seen is not None:
            seen.add(key)
        return dict.__getitem__(self, key)

    def get(self, key, default=None):
        seen = READS.get()
        if seen is not None:
            seen.add(key)
        return dict.get(self, key, default)

    def __contains__(self, key):
        seen = READS.get()
        if seen is not None:
            seen.add(key)
        return dict.__contains__(self, key)

    def __iter__(self):
        note(("scan", "*"))
        return dict.__iter__(self)

    def __len__(self):
        note(("scan", "*"))
        return dict.__len__(self)

    def keys(self):
        note(("scan", "*"))
        return dict.keys(self)

    def values(self):
        note(("scan", "*"))
        return dict.values(self)

    def items(self):
        note(("scan", "*"))
        return dict.items(self)

    def copy(self):
        note(("scan", "*"))
        return dict.copy(self)


def of_kind(records, kind):
    """The identifiers and records of one kind, such as V for the verifications, in catalogue order. The pass is
    noted as a read of the whole kind, so adding, changing or deleting any record of that kind affects the reader."""
    note(("scan", kind))
    size = len(kind)
    return ((key, item) for key, item in dict.items(records)
            if isinstance(key, str) and key.startswith(kind) and key[size:size + 1].isdigit())


def number(value, names, fixed=None):
    """Evaluate only when the necessary parameters are known exactly."""
    if isinstance(value, Fraction):
        return value
    if isinstance(value, (int, float)) and not isinstance(value, bool):
        return Fraction(str(value))
    if not isinstance(value, dict) or "expression" not in value:
        return None
    source = value["expression"]
    used = set(variables(parse(source)))
    missing = used.difference(names)
    require(not missing, f"Undeclared variables {sorted(missing)} in {source}")
    values = {k: v for k, v in (fixed or {}).items() if type(v) in (int, Fraction)}
    if used <= values.keys():
        try:
            return evaluate(source, values)
        except UnsupportedValue:
            pass
    return None


def check_value(name, declaration, value, records, names):
    kind = declaration["type"]
    source = parameter_name(value)
    if source is not None:
        require(source in names, f"Undeclared parameter {source}")
        if isinstance(names, dict):
            actual = names[source]["type"]
            require((actual in SCALARS) == (kind in SCALARS), f"Incompatible binding of {source} to {name}")
            if kind in INTEGERS:
                require(actual in INTEGERS, f"Expected an integer parameter for {name}")
        return
    if kind in SCALARS:
        validator("common", "domainId").validate(value)
        domain = records[value]
        if kind in ("field", "finite-field", "integral-domain") and domain["kind"] == "individual":
            require(domain.get("characteristic") != 1, f"{name} cannot be the zero ring")
            if kind == "finite-field":
                require(not isinstance(domain.get("cardinality"), dict)
                        or "infinite" not in domain["cardinality"], f"{name} must be finite")
    elif kind == "boolean":
        require(isinstance(value, bool), f"{name} must be boolean")
    elif kind == "string":
        require(isinstance(value, dict) and "literal" in value, f"{name} requires a text literal")
    elif kind in INTEGERS:
        n = number(value, names)
        if n is None and isinstance(value, dict) and "expression" in value:
            return
        require(n is not None and n.denominator == 1, f"{name} requires an integer")
        if kind != "integer":
            require(n >= (0 if kind == "nonnegative-integer" else 1), f"Invalid {kind} for {name}")
        if kind in ("prime", "prime-power", "odd-prime"):
            require(n > 1 and (kind != "odd-prime" or n % 2), f"Invalid {kind} for {name}")


def choices(values, declarations, records, names=None):
    for name, value in values.items():
        require(name in declarations, f"Undeclared parameter or option {name}")
        if isinstance(value, str):
            require(value in records, f"Unknown scalar domain {value}")
        check_value(name, declarations[name], value, records, names if names is not None else declarations)


def combine(*assignments):
    fixed = {}
    for values in assignments:
        for key, value in values.items():
            require(key not in fixed or fixed[key] == value, f"Conflicting values for {key}")
            fixed[key] = value
    return fixed


def scope(record, mapping, records):
    fixed = record.get("parameters", {})
    choices(fixed, mapping["parameters"], records)
    if "domain" in record:
        fixed = combine(fixed, {mapping["base_ring"]: record["domain"]})
    return fixed


def assumptions(facts, declarations, fixed, records):
    constraints = {}
    for fact in facts:
        name, predicate = fact["parameter"], fact["predicate"]
        require(name in declarations, f"Undeclared assumption parameter {name}")
        if predicate in ("equals-domain", "in-domain", "characteristic-equal",
                         "characteristic-not-equal", "invertible", "square", "nonzero-ring",
                         "field", "algebraically-closed", "integral-domain"):
            require(declarations[name]["type"] in SCALARS, f"{predicate} requires a scalar domain")
        if predicate == "congruent":
            require(declarations[name]["type"] in INTEGERS, "congruent requires an integer parameter")
            require(fact["value"] < fact["modulus"], "A congruence needs a remainder below its modulus")
        if predicate == "equals-domain":
            fixed = combine(fixed, {name: fact["domain"]})
        if predicate.startswith("characteristic-"):
            same = predicate == "characteristic-equal"
            rules = constraints.setdefault(name, {})
            require(rules.setdefault(fact["value"], same) == same,
                    f"Conflicting characteristic conditions on {name}")
            require(sum(rules.values()) <= 1, f"Several characteristics required for {name}")
        if "value" in fact:
            number(fact["value"], declarations, fixed)
    for name, domain in fixed.items():
        if name not in declarations or declarations[name]["type"] not in SCALARS:
            continue
        if parameter_name(domain) is not None:
            continue
        characteristic = records[domain].get("characteristic")
        if isinstance(characteristic, int):
            for value, same in constraints.get(name, {}).items():
                require((characteristic == value) == same, f"Characteristic conflict for {name}")
            for fact in facts:
                if (fact["parameter"] == name and fact["predicate"] == "invertible"
                        and characteristic > 0 and isinstance(fact["value"], int)):
                    require(gcd(fact["value"], characteristic) == 1,
                            f"{fact['value']} is not invertible in {domain}")


def bindings(item, target, declarations, records, fixed=None):
    values = bind_parameters(item, target, fixed or {}, partial=True)
    expected = target.get("parameters", {})
    for key, value in item["bindings"].items():
        if isinstance(value, dict) and "expression" in value:
            require(expected[key]["type"] not in SCALARS, f"Expected a scalar domain for {key}")
            number(value, declarations, fixed)
    choices(item["bindings"], expected, records, declarations)
    choices(values, expected, records, declarations)
    return values


def dimension(space, names, fixed=None):
    size = number(space.get("dimension"), names, fixed)
    if size is not None:
        require(size > 0 and size.denominator == 1, "Dimension must be a positive integer")
        if "basis" in space:
            require(len(space["basis"]) == size, "Basis length disagrees with dimension")
        return int(size)
    if "basis" in space:
        return len(space["basis"])


def dimensions(mapping, records, fixed=None):
    declarations = mapping["parameters"]
    sizes = []
    for space in [*mapping["inputs"], mapping["output"]]:
        size = dimension(space, declarations, fixed)
        if "object" in space:
            obj = records[space["object"]]
            values = bindings(space, obj, declarations, records, fixed)
            inherited = dimension(obj, obj["parameters"], values)
            if inherited is not None:
                require(size is None or size == inherited, f"Space disagrees with {obj['id']} dimension")
                size = inherited
        sizes.append(size)
    return sizes


def invertible_primes(primes, facts, base, domain, records, subject="A coefficient divides by"):
    """Require every prime dividing a coefficient's denominator, or a divisor's constant factor, to be invertible in
    the base ring."""
    record = records[domain] if isinstance(domain, str) else {}
    characteristic = record.get("characteristic")
    field = record.get("type") in ("field", "finite-field")
    excluded = set()
    units = []
    for fact in facts:
        if fact["parameter"] != base:
            continue
        predicate, value = fact["predicate"], fact.get("value")
        if predicate == "field":
            field = True
        elif predicate == "characteristic-equal" and isinstance(value, int):
            characteristic = value
        elif predicate == "characteristic-not-equal" and isinstance(value, int):
            excluded.add(value)
        elif predicate == "invertible" and type(value) is int:
            units.append(value)
    for prime in sorted(primes):
        if any(u % prime == 0 for u in units):
            continue
        if field and (prime in excluded or isinstance(characteristic, int) and characteristic != prime):
            continue
        raise ValueError(f"{subject} {prime}, which needs the assumption "
                         f"{{parameter: {base}, predicate: invertible, value: {prime}}} or a field of another characteristic")


def characteristic(facts, base, domain, records):
    """The positive characteristic that a scope fixes for the base ring, or 0."""
    value = records[domain].get("characteristic") if isinstance(domain, str) else None
    if isinstance(value, int) and value > 0:
        return value
    for fact in facts:
        if (fact["parameter"] == base and fact["predicate"] == "characteristic-equal"
                and isinstance(fact.get("value"), int) and fact["value"] > 0):
            return fact["value"]
    return 0


def compatible(rule, mapping, domain, records):
    if "arities" in rule:
        require(len(mapping["inputs"]) in rule["arities"], f"Incorrect arity for {rule['id']}")
    if "map_kinds" in rule:
        require(mapping["kind"] in rule["map_kinds"], f"Incompatible map kind for {rule['id']}")
    if "polynomial" in mapping and "polynomial_equalities" in rule:
        require(mapping["polynomial"]["equality"] in rule["polynomial_equalities"],
                f"Incompatible polynomial equality for {rule['id']}")
    if parameter_name(domain) is not None:
        domain = None
    domains = rule.get("domains", [])
    if domain and domains and all(records[d]["kind"] == "individual" for d in [domain, *domains]):
        require(domain in domains, f"Domain {domain} excluded by {rule['id']}")
    fixed = {mapping["base_ring"]: domain} if domain else {}
    assumptions(rule.get("assumptions", []), mapping["parameters"] | rule.get("parameters", {}), fixed, records)


def cost_rules(measure, model, model_ref):
    if "models" in measure:
        require(any(pin(ref) == pin(model_ref) and
                    all(model_ref.get("parameters", {}).get(k) == v
                        for k, v in ref.get("parameters", {}).items())
                    for ref in measure["models"]), f"Model is incompatible with {measure['id']}")
    if "operations" in model:
        unknown = set(measure.get("costs", {})).difference(model["operations"])
        require(not unknown, f"Operations absent from {model['id']}: {sorted(unknown)}")


def cost(record, mapping, records, fixed, names):
    model_ref = record["model"]
    model = records[pin(model_ref)]
    measure = records[pin(record["measure"])]
    domain = fixed.get(mapping["base_ring"])
    compatible(model, mapping, domain, records)
    for rule in [measure, *(records[pin(c["measure"])] for c in record.get("constraints", [])),
                 *(records[pin(c["measure"])] for c in measure.get("components", {}).values())]:
        cost_rules(rule, model, model_ref)
        compatible(rule, mapping, domain, records)
        if rule is not measure:
            require("components" not in rule, "Constraints and components require scalar measures")
    for constraint in record.get("constraints", []):
        require("components" not in records[pin(constraint["measure"])], "Constraint requires a scalar measure")
    asym = record.get("asymptotic", {})
    names = set(names) | set(asym.get("variables", {})) | set(asym.get("definitions", {}))
    names.update(q["parameter"] for q in asym.get("quantifiers", []))
    names.update(model.get("parameters", {}))
    names.update(measure.get("parameters", {}))
    for expression in asym.get("definitions", {}).values():
        number(expression, names, fixed)
    for constraint in record.get("constraints", []):
        number(constraint["value"], names, fixed)
    vector = "components" in measure
    if "objective" in record and record["objective"] != "feasibility":
        require(vector == (record["objective"] == "complete-frontier"), "Wrong measure for problem objective")
    if "value" not in record:
        return
    value = record["value"]
    points = value.get("points", [value]) if isinstance(value, dict) else [value]
    for point in points:
        require(vector == (isinstance(point, dict) and "costs" in point), "Wrong scalar or vector cost")
        if vector:
            require(point["costs"].keys() == measure["components"].keys(), "Cost vector components disagree")
        for v in point["costs"].values() if vector else [point]:
            n = number(v, names, fixed)
            if n is not None and not asym:
                require(n >= 0, "Negative cost")


def circuit_claim(entry, computed, fixed, options):
    """Compare a cost recomputed from a circuit file with the cost that the record states for it."""
    if "asymptotic" in entry:
        return
    parameters = combine(fixed, substitute(combine(options, entry.get("options", {})), fixed))
    for ref in ("model", "measure"):
        parameters = combine(parameters, substitute(entry[ref].get("parameters", {}), parameters))
    value = entry["value"]
    if isinstance(computed, dict):
        require(isinstance(value, dict) and "costs" in value, "Expected a cost vector for a measure with components")
        pairs = [(f"{key} ", computed[key], value["costs"][key]) for key in computed]
    else:
        pairs = [("", computed, value)]
    for label, total, stated in pairs:
        claimed = number(stated, parameters, parameters)
        require(claimed is not None, "Expected a concrete cost for a circuit")
        matches = {"exact": total == claimed, "lower-bound": total >= claimed, "upper-bound": total <= claimed}
        require(matches.get(entry["relation"], True),
                f"The circuit file gives the {label}cost {total}, which conflicts with {entry['relation']} {claimed}")


def result_link(result, link, question, records):
    require(result["map"] == question["map"], "Problem refers to a different map")
    role = link["role"]
    if role == "partial-progress":
        return
    for key in ("measure", "model"):
        require(result[key] == question[key], f"Different {key} in linked problem")
    if role == "special-case":
        if all("domain" in entry and records[entry["domain"]]["kind"] == "individual"
               for entry in (result, question)):
            require(result["domain"] == question["domain"], "Special case has a different scalar domain")
        combine(result.get("parameters", {}), question.get("parameters", {}))
        return
    for key in ("domain", "parameters"):
        if key in result and result[key] != question.get(key):
            if key == "parameters" and all(question.get(key, {}).get(k) == v for k, v in result[key].items()):
                continue
            raise ValueError(f"Result restricts {key} beyond linked problem")
    require(all(f in question.get("assumptions", []) for f in result.get("assumptions", [])),
            "Result has additional assumptions beyond linked problem")
    for key in ("constraints", "asymptotic"):
        left, right = result.get(key, []), question.get(key, [])
        if key == "constraints":
            require(len(left) == len(right) and all(c in right for c in left), "Problem constraints differ")
        else:
            require(left == right, "Asymptotic limits differ")
    answers = {"exact-value": {"exact"}, "complete-frontier": {"complete-frontier"},
               "asymptotic-order": {"big-theta", "asymptotic-equivalence"},
               "asymptotic-equivalence": {"asymptotic-equivalence"},
               "feasibility": {"feasible", "infeasible"}}
    allowed = {"resolves": answers[question["objective"]],
               "lower-bound": {"exact", "lower-bound", "big-omega", "little-omega", "big-theta", "asymptotic-equivalence"},
               "upper-bound": {"exact", "upper-bound", "big-o", "little-o", "big-theta", "asymptotic-equivalence"}}
    require(result["relation"] in allowed[role], f"Relation cannot serve as {role} for {question['objective']}")


# the catalogue's own Lean library, whose proofs are never marked external
LIBRARY = "P000500"


def marked_external(node):
    """Every citation or proof within a record that is marked external, wherever it occurs."""
    if isinstance(node, dict):
        if node.get("external") is True and "reference" in node:
            yield node
        for value in node.values():
            yield from marked_external(value)
    elif isinstance(node, list):
        for value in node:
            yield from marked_external(value)


def has_passed_run(verification, key, origin):
    """Whether a run of a verification from the given origin passed for the record with this identifier."""
    for run in verification.get("runs", []):
        outcome = run["outcomes"].get(key, {}).get("outcome") if "outcomes" in run else run.get("outcome")
        if run["origin"] == origin and outcome == "passed":
            return True
    return False


def check_external(record, records):
    """A proof marked external cites a declaration of a formalization other than the catalogue's own library, and no
    run of a verification by the catalogue has rebuilt that formalization for the record."""
    found = list(marked_external(record))
    if not found:
        return
    require(not record["id"].startswith("V"), "A verification states the origin of each run instead of marking its "
                                              "source external")
    verifications = [v for _, v in of_kind(records, "V")]
    for citation in found:
        key = citation["reference"]
        require("declaration" in citation, "A citation marked external names the declaration that proves the claim")
        require(key != LIBRARY, f"{key} is the catalogue's own Lean library, so its proofs are not external")
        require(records[key]["type"] == "formalization", f"{key} is not a formalization, so it cannot be marked external")
        for verification in verifications:
            if (verification["source"]["reference"] == key and record["id"] in set(_target_ids(verification))
                    and has_passed_run(verification, record["id"], "opentanuki")):
                raise ValueError(f"{verification['id']} rebuilt the proof in {key} for {record['id']}, so it is not "
                                 "external")


def check_software(project, records):
    if "repository" in project:
        source = records[project["repository"]]
        require("repository" in source or source["type"] == "repository",
                "Software repository must identify a source repository")
    for kind in ("object", "map"):
        for case in project.get("supports", {}).get(kind + "s", []):
            subject = records[case[kind]]
            base = subject.get("base_ring")
            if "domain" in case:
                require(base, "Software support with a domain requires a base ring")
                require(base not in case.get("parameters", {}), "Specify the supported base ring only once")
            fixed = scope(case, subject, records)
            choices(fixed, subject["parameters"], records)
            assumptions(case.get("assumptions", []), subject["parameters"], fixed, records)


def architecture(value):
    name = value.lower().replace("-", "_")
    return {"amd64": "x86_64", "arm64": "aarch64"}.get(name, name)


def precision(value):
    name = value.lower()
    return {"float": "float32", "binary32": "float32", "double": "float64", "binary64": "float64"}.get(name, name)


def extensions(record, field="instruction_sets"):
    return {name.lower().replace("-", "") for name in record.get(field, [])}


def check_kernel(kernel, records):
    impl = records[kernel["implementation"]]
    circuit = records[kernel["circuit"]]
    require(impl["algorithm"] == circuit["algorithm"], "Kernel and implementation use different algorithms")
    require(impl.get("circuit", circuit["id"]) == circuit["id"], "Kernel and implementation use different circuits")
    alg = records[impl["algorithm"]]
    mapping = records[alg["map"]]
    chain = [alg, impl, circuit]
    combine(impl.get("options", {}), circuit.get("options", {}))
    if "fallback" in kernel:
        other = records[kernel["fallback"]["circuit"]]
        require(other["id"] != circuit["id"], "A fallback must use a different circuit")
        alternate = records[other["algorithm"]]
        require(alternate["map"] == mapping["id"], "Fallback computes a different map")
        chain.extend([alternate, other])
    fixed = combine(*(scope(item, mapping, records) for item in chain))
    # Restrictions on the shared map parameters apply across both evaluation paths.
    shared = [fact for item in chain for fact in item.get("assumptions", [])
              if fact["parameter"] in mapping["parameters"]]
    assumptions(shared, mapping["parameters"], fixed, records)

    arch = architecture(kernel["architecture"])
    isa = extensions(kernel)
    if "architectures" in impl:
        require(arch in {architecture(a) for a in impl["architectures"]}, "Unsupported kernel architecture")
    require(arch != "generic" or not isa, "A generic kernel cannot require processor extensions")
    for feature in isa:
        if feature.startswith(("avx", "sse")):
            require(arch in {"x86", "x86_64"}, "x86 extension on a non-x86 kernel")
        if feature in {"neon", "sve", "sve2"}:
            require(arch in {"arm", "aarch64"}, "Arm extension on a non-Arm kernel")
    require(extensions(impl) <= isa, "Kernel omits an implementation requirement")
    if "optional_instruction_sets" in impl:
        available = extensions(impl) | extensions(impl, "optional_instruction_sets")
        require(isa <= available, "Unsupported kernel instruction set")
    if "data_types" in impl:
        require(set(map(precision, kernel["data_types"])) <= set(map(precision, impl["data_types"])),
                "Unsupported kernel coefficient type")
    if "symbols" in kernel:
        require(set(kernel["symbols"]) == set(kernel["data_types"]), "Kernel symbols must cover its data types")


def check_measured_kernel(study, participant, kernel):
    require(participant["id"] == kernel["implementation"], "Kernel belongs to a different implementation")
    environment = study["environment"]
    target = architecture(kernel["architecture"])
    if "architecture" in environment:
        require(target in {"generic", architecture(environment["architecture"])}, "Benchmark architecture mismatch")
    settings = participant if "instruction_sets" in participant else environment
    if "instruction_sets" in settings:
        require(extensions(kernel) <= extensions(settings), "Benchmark lacks a required kernel instruction set")
    types = set(map(precision, kernel["data_types"]))
    for field in ("input", "output"):
        require(precision(study["arithmetic"][field]) in types, f"Unsupported kernel {field} type")
    if "revision" in participant:
        require(participant["revision"] == kernel["source"]["revision"], "Benchmark kernel revision mismatch")


def benchmark(study, records, mapping, fixed):
    circuits = {}
    for name, participant in study["implementations"].items():
        impl = records[participant["id"]]
        alg = records[impl["algorithm"]]
        require(alg["map"] == mapping["id"], f"Benchmark participant {name} computes a different map")
        choices(participant.get("options", {}), alg.get("options", {}), records,
                mapping["parameters"] | alg.get("options", {}))
        circuit = impl.get("circuit")
        if "kernel" in participant:
            kernel = records[participant["kernel"]]
            check_measured_kernel(study, participant, kernel)
            circuit = kernel["circuit"]
        circuits[name] = records[circuit] if circuit else {}
        combine(impl.get("options", {}), participant.get("options", {}), circuits[name].get("options", {}))
    for name, experiment in study["experiments"].items():
        values = combine(fixed, scope(experiment, mapping, records))
        rows = experiment["measurements"]
        metrics = experiment.get("accuracy", {}).get("metrics", {})
        measured = {}
        for alias, row in rows.items():
            require(alias in study["implementations"], f"Unknown participant {alias} in {name}")
            impl = records[study["implementations"][alias]["id"]]
            alg = records[impl["algorithm"]]
            chain = [impl, alg, circuits[alias]]
            participant = study["implementations"][alias]
            if "kernel" in participant:
                kernel = records[participant["kernel"]]
                if "fallback" in kernel:
                    fallback = records[kernel["fallback"]["circuit"]]
                    chain.extend([fallback, records[fallback["algorithm"]]])
            selected = combine(values, *(scope(item, mapping, records) for item in chain))
            facts = [fact for item in [study, experiment, *chain] for fact in item.get("assumptions", [])
                     if fact["parameter"] in mapping["parameters"]]
            assumptions(facts, mapping["parameters"], selected, records)
            both = "accuracy" in experiment and "timing" in experiment
            accuracy = (row["accuracy"] if both else row) if metrics else {}
            measured[alias] = accuracy
            require(accuracy.keys() <= metrics.keys(), f"Unknown accuracy metric in {name}")
            stats = list(accuracy.values())
            if "timing" in experiment:
                stats.append(row["timing"] if both else row)
            for item in stats:
                interval = item.get("interval")
                require(not interval or interval[0] <= interval[1], f"Reversed interval in {name}")
                if "minimum" in item and "maximum" in item:
                    require(item["minimum"] <= item["maximum"], f"Reversed range in {name}")
        for ratio in experiment.get("ratios", []):
            a, b = ratio["numerator"], ratio["denominator"]
            require(a != b and a in rows and b in rows, f"Invalid ratio participants in {name}")
            if "metric" in ratio:
                require(ratio["metric"] in measured[a] and ratio["metric"] in measured[b],
                        f"Ratio of unmeasured metric in {name}")
            interval = ratio.get("interval")
            require(not interval or interval[0] <= interval[1], f"Reversed ratio interval in {name}")
