"""Check the isomorphic-to relationships between maps.

Two maps that agree after invertible linear changes of coordinates are isomorphic, and the relationship is symmetric,
so it is declared on one of the two maps only and the website shows it on both pages. An explicit identification
must fit the spaces of both maps: it keeps the number of inputs, a signed permutation permutes the basis of its space
up to signs, and a matrix is square, of the size of its space, with a nonzero determinant.
"""

from fractions import Fraction

from . import checks


def _fixed(item, mapping):
    """Parameter values of this map fixed by the assumptions of the relationship, such as n = 3."""
    return {a["parameter"]: a["value"] for a in item.get("assumptions", [])
            if a["predicate"] == "equal" and type(a.get("value")) is int and a["parameter"] in mapping["parameters"]}


def _target_values(item, values):
    """Numeric values of the target's parameters given by the bindings, with this map's fixed values passed on."""
    out = {}
    for key, value in item.get("bindings", {}).items():
        if type(value) is int:
            out[key] = value
        elif isinstance(value, dict) and value.get("parameter") in values:
            out[key] = values[value["parameter"]]
    return out


def _sizes(mapping, records, fixed):
    try:
        return checks.dimensions(mapping, records, fixed)
    except (ValueError, KeyError, TypeError):
        return None


def _determinant(rows):
    a = [[Fraction(x) for x in row] for row in rows]
    n, det = len(a), Fraction(1)
    for col in range(n):
        pivot = next((r for r in range(col, n) if a[r][col]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != col:
            a[col], a[pivot] = a[pivot], a[col]
            det = -det
        det *= a[col][col]
        for r in range(col + 1, n):
            factor = a[r][col] / a[col][col]
            a[r] = [x - factor * y for x, y in zip(a[r], a[col])]
    return det


def _check_change(change, size, form, where):
    """Errors in one coordinate change of a space with the given dimension, or None when it is symbolic."""
    if form == "signed-permutation":
        if size is not None and len(change) != size:
            return f"{where} lists {len(change)} basis vectors for a space of dimension {size}"
        if sorted(abs(x) for x in change) != list(range(1, len(change) + 1)):
            return f"{where} is not a signed permutation of 1, ..., {len(change)}"
        return None
    if any(len(row) != len(change) for row in change):
        return f"{where} is not a square matrix"
    if size is not None and len(change) != size:
        return f"{where} has size {len(change)} for a space of dimension {size}"
    if _determinant(change) == 0:
        return f"{where} is not invertible"
    return None


def identification_errors(mapping, item, records):
    """Errors in the identification of one isomorphic-to relationship of a map."""
    spec = item.get("identification")
    if not spec:
        return []
    target = records[item["map"]]
    if len(mapping["inputs"]) != len(target["inputs"]):
        return [f"isomorphic-to {target['id']} identifies maps with {len(mapping['inputs'])} and "
                f"{len(target['inputs'])} inputs"]
    fixed = _fixed(item, mapping)
    ours = _sizes(mapping, records, fixed) or [None] * (len(mapping["inputs"]) + 1)
    theirs = _sizes(target, records, _target_values(item, fixed)) or [None] * (len(target["inputs"]) + 1)
    errors = []
    for i, (a, b) in enumerate(zip(ours, theirs)):
        if a is not None and b is not None and a != b:
            space = f"input {i + 1}" if i < len(mapping["inputs"]) else "the output"
            errors.append(f"isomorphic-to {target['id']} identifies {space} of dimension {a} with one of dimension {b}")
    form = spec["type"]
    if form == "identical":
        return errors
    changes = list(spec.get("inputs", []))
    if changes and len(changes) != len(mapping["inputs"]):
        errors.append(f"isomorphic-to {target['id']} gives {len(changes)} input changes for "
                      f"{len(mapping['inputs'])} inputs")
        return errors
    if "output" in spec:
        changes.append(spec["output"])
    for i, change in enumerate(changes):
        last = i == len(changes) - 1 and "output" in spec
        where = f"The change of {'the output' if last else f'input {i + 1}'} for {target['id']}"
        size = ours[-1] if last else ours[i]
        message = _check_change(change, size, form, where)
        if message:
            errors.append(message)
    return errors


def declarations(key, mapping, records):
    """The maps that one map declares isomorphic to it, each with the errors in its identification."""
    for item in mapping.get("relationships", []):
        if item["type"] != "isomorphic-to" or item["map"] == key or item["map"] not in records:
            continue
        yield item["map"], identification_errors(mapping, item, records)


def check(records, selected=None, found=None):
    """Pairs of map identifiers and messages for every inconsistent isomorphic-to relationship.

    The identifications of the selected maps are checked. When found is given, the identification errors come from
    it instead, keyed by map, and every other map counts as already checked. The rule that only one of two maps
    declares their relationship always looks at every map."""
    declared = {}
    problems = []
    for key, mapping in sorted((k, v) for k, v in dict.items(records)
                               if isinstance(k, str) and k.startswith("M") and k[1:].isdigit()):
        if found is not None and key in found:
            pairs = found[key]
        elif found is None and (selected is None or key in selected):
            pairs = declarations(key, mapping, records)
        else:
            pairs = ((item["map"], []) for item in mapping.get("relationships", [])
                     if item["type"] == "isomorphic-to" and item["map"] != key and item["map"] in records)
        for target, messages in pairs:
            declared.setdefault(key, set()).add(target)
            problems.extend((key, message) for message in messages)
    for key, targets in sorted(declared.items()):
        for other in sorted(targets):
            if key < other and key in declared.get(other, set()):
                problems.append((other, f"isomorphic-to {key} is also declared on {key}; declare it on one map only"))
    return problems
