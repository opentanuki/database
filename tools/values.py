"""Shared parameter substitutions for records, map spaces and page assessments."""

from fractions import Fraction

from .expressions import UnsupportedValue, evaluate, parse


def variables(node):
    if node[0] == "variable":
        yield node[1]
    for child in node[1:]:
        if isinstance(child, tuple):
            yield from variables(child)


def parameter_name(value):
    if isinstance(value, dict):
        return value.get("parameter")


def substitute(bindings, parameters, *, partial=False):
    """Keep literal wrappers until concrete instantiation. Leave unresolved values out of partial scopes."""
    result = {}
    for name, value in bindings.items():
        source = parameter_name(value)
        if source is not None:
            if source not in parameters:
                if partial:
                    continue
                raise ValueError(f"Missing value for parameter {source}")
            value = parameters[source]
        elif isinstance(value, dict) and "expression" in value:
            formula = value["expression"]
            if partial and any(type(parameters.get(k)) not in (int, Fraction) for k in variables(parse(formula))):
                continue
            try:
                value = evaluate(formula, parameters)
            except UnsupportedValue:
                if partial:
                    continue
                raise
            if value.denominator == 1:
                value = value.numerator
        result[name] = value
    return result


def bind_parameters(occurrence, target, parameters, *, partial=False):
    """Check the target and the exact set of declared keys before any substitution."""
    if "object" in occurrence and occurrence["object"] != target["id"]:
        raise ValueError("Wrong object for this occurrence")
    expected = target.get("parameters", {})
    bindings = occurrence["bindings"]
    if bindings.keys() != expected.keys():
        raise ValueError(f"Bindings for {target['id']} must name exactly {sorted(expected)}")
    return substitute(bindings, parameters, partial=partial)
