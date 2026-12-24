"""Conservative overlap checks for opposing property assertions."""

from collections import defaultdict
from itertools import combinations
from math import gcd, isqrt

_NUMERIC = {"positive-integer", "nonnegative-integer", "integer", "dimension"}
_RING_FACTS = {"characteristic-equal", "characteristic-not-equal", "equals-domain",
               "nonzero-ring", "field", "integral-domain", "invertible"}


def _integer_case(facts, kind):
    # Inclusive endpoints of an integer interval, with finitely many exclusions.
    low = {"positive-integer": 1, "dimension": 1, "nonnegative-integer": 0}.get(kind)
    high = None
    excluded = set()
    unknown = False
    for fact in facts:
        op, n = fact["predicate"], fact.get("value")
        if op == "positive":
            op, n = "at-least", 1
        if op == "nonzero":
            op, n = "not-equal", 0
        if type(n) is not int or op not in {"equal", "not-equal", "less-than", "at-most", "greater-than", "at-least"}:
            unknown = True
            continue
        if op == "not-equal":
            excluded.add(n)
        if op in ("equal", "greater-than", "at-least"):
            start = n + (op == "greater-than")
            low = start if low is None else max(low, start)
        if op in ("equal", "less-than", "at-most"):
            end = n - (op == "less-than")
            high = end if high is None else min(high, end)
    if low is not None and high is not None:
        if high - low + 1 <= sum(low <= n <= high for n in excluded):
            return False
    return None if unknown else True


def _ring_case(facts, kind, records):
    predicates = {f["predicate"] for f in facts}
    domains = {f["domain"] for f in facts if f["predicate"] == "equals-domain"}
    chars = {f["value"] for f in facts if f["predicate"] == "characteristic-equal"}
    excluded = {f["value"] for f in facts if f["predicate"] == "characteristic-not-equal"}
    unknown = bool(predicates - _RING_FACTS)
    if len(domains) > 1:
        return False
    domain = records.get(next(iter(domains), None), {}) if records is not None else {}
    if domains and not domain and len(predicates) > 1:
        unknown = True
    if isinstance(domain.get("characteristic"), int):
        chars.add(domain["characteristic"])
    if len(chars) > 1 or chars & excluded:
        return False
    characteristic = next(iter(chars), None)
    domain_type = domain.get("type", kind)
    field = domain_type in ("field", "finite-field") or kind in ("field", "finite-field")
    integral = field or "integral-domain" in (kind, domain_type)
    if "field" in predicates and not field and domains:
        unknown = True
    if "integral-domain" in predicates and not integral and domains:
        unknown = True
    needs_domain = integral or bool(predicates & {"field", "integral-domain"})
    if characteristic == 1 and (needs_domain or "nonzero-ring" in predicates):
        return False
    if characteristic == 0 and "finite-field" in (kind, domain_type):
        return False
    if characteristic and needs_domain:
        if characteristic > 2**31 - 1:
            unknown = True
        elif any(characteristic % d == 0 for d in range(2, isqrt(characteristic) + 1)):
            return False
    if domains and characteristic is None and predicates - {"equals-domain"}:
        unknown = True
    for fact in facts:
        if fact["predicate"] == "invertible":
            n = fact["value"]
            if type(n) is not int or characteristic is None:
                unknown = True
            elif characteristic > 0:
                if gcd(n, characteristic) != 1:
                    return False
            elif n == 0:
                return False
            elif not field and abs(n) != 1:
                unknown = True
    return None if unknown else True


def overlap(facts, declarations, records=None):
    """Return True, False or None for known overlap, disjointness or unresolved conditions."""
    groups = defaultdict(list)
    for fact in facts:
        groups[fact["parameter"]].append(fact)
    unknown = False
    for name, group in groups.items():
        declaration = declarations.get(name, {})
        kind = declaration.get("type")
        if kind in _NUMERIC:
            answer = _integer_case(group, kind)
        elif any(f["predicate"] in _RING_FACTS for f in group):
            answer = _ring_case(group, kind, records)
        else:
            answer = None
        if answer is False:
            return False
        if answer is None or declaration.get("constraints"):
            unknown = True
    return None if unknown else True


def property_conflicts(record, records=None, reviews=()):
    """Reject established contradictions and flag possible overlaps for review."""
    warnings = []
    declarations = record.get("parameters", {})
    properties = record.get("properties", [])
    reviewed = reviewed_pairs(reviews, properties)
    for (i, left), (j, right) in combinations(enumerate(properties), 2):
        if left["property"] != right["property"] or left["value"] == right["value"]:
            continue
        a, b = left.get("assumptions", []), right.get("assumptions", [])
        identical = len(a) == len(b) and all(f in b for f in a)
        result = overlap(a + b, declarations, records)
        if identical or result is True:
            raise ValueError(f"Conflicting values for {left['property']} under overlapping conditions")
        if result is None and (i, j) not in reviewed:
            warnings.append(f"Review possibly overlapping conditions for {left['property']}")
    return warnings


def reviewed_pairs(entries, properties):
    """Resolve each reviewed pair against both complete assertions in this object."""
    pairs = set()
    if not isinstance(entries, (list, tuple)):
        raise ValueError("Expected a list of disjointness reviews")
    for entry in entries:
        if not isinstance(entry, dict) or set(entry) != {"property", "holds", "fails"}:
            raise ValueError("A disjointness review needs a property and both sets of conditions")
        sides = (entry["holds"], entry["fails"])
        if not all(isinstance(side, list) and side for side in sides) or not any(
                isinstance(f, dict) and f.get("predicate") == "custom" for side in sides for f in side):
            raise ValueError("A review requires conditional assertions involving a custom condition")
        indices = []
        for value, field in ((True, "holds"), (False, "fails")):
            facts = entry[field]
            matches = [i for i, item in enumerate(properties)
                       if item["property"] == entry["property"] and item["value"] is value
                       and item.get("assumptions") == facts]
            if len(matches) != 1:
                raise ValueError(f"Stale disjointness review for {entry['property']} ({field})")
            indices.append(matches[0])
        pair = tuple(sorted(indices))
        if pair in pairs:
            raise ValueError("Duplicate disjointness review")
        pairs.add(pair)
    return pairs
