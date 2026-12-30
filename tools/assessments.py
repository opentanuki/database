"""Progress indicators for object and map pages. No inference from benchmarks or votes."""

from math import gcd

from .values import substitute

COLORS = {
    "nothing-known": "white",
    "little-known": "red",
    "significant-progress": "yellow",
    "well-understood": "green",
    "unassessed": None,
}


def active(record):
    return record.get("lifecycle", {}).get("status", "active") == "active"


def accepted(result):
    return active(result) and result.get("status") == "established" and result.get("review") == "accepted"


def occurrences(mapping):
    return [*mapping["inputs"], mapping["output"], mapping["definition"]]


def associated(subject, mapping):
    if not mapping:
        return False
    key = subject["id"]
    return (key == mapping["id"] or key in mapping.get("objects", [])
            or any(space.get("object") == key for space in occurrences(mapping)))


def built_on(subject, mapping, records):
    """True when the map acts on an object whose complexity questions are also the subject's: an algebra recorded
    as the algebra of the subject, as a group algebra is of its group, or an object that the subject specializes or
    is isomorphic to."""
    covering = {edge.get("object") for edge in subject.get("relationships", [])
                if edge.get("type") in ("specialization-of", "isomorphic-to")}
    keys = [space.get("object") for space in occurrences(mapping)] + list(mapping.get("objects", []))
    for key in keys:
        if key in covering:
            return True
        source = records.get(key)
        if source and any(edge.get("type") == "algebra-of" and edge.get("object") == subject["id"]
                          for edge in source.get("relationships", [])):
            return True
    return False


def _compatible(record, requested, mapping, subject, records):
    """Exclude concrete conflicts. No general inference from arbitrary conditions."""
    fixed = dict(record.get("parameters", {}))
    base = mapping["base_ring"]
    if "domain" in record:
        fixed[base] = record["domain"]
    for fact in record.get("assumptions", []):
        if fact["predicate"] == "equals-domain":
            fixed[fact["parameter"]] = fact["domain"]
    selection = dict(requested.get("parameters", {}))
    if "domain" in requested:
        selection[subject["base_ring"]] = requested["domain"]
    if subject["id"] == mapping["id"]:
        choices = [fixed]
    else:
        choices = []
        for space in occurrences(mapping):
            if space.get("object") != subject["id"]:
                continue
            choices.append(substitute(space["bindings"], fixed, partial=True))
        if not choices:
            choices.append({subject["base_ring"]: fixed[base]}
                           if base in fixed and "base_ring" in subject else {})
    if not any(all(name not in values or values[name] == val for name, val in selection.items())
               for values in choices):
        return False
    if "domain" in requested:
        characteristic = records[requested["domain"]].get("characteristic")
        if isinstance(characteristic, int):
            sources = [record] + [records[(record[k]["id"], record[k]["version"])]
                                  for k in ("model", "measure")]
            for source in sources:
                for fact in source.get("assumptions", []):
                    if fact["parameter"] != base:
                        continue
                    test, value = fact["predicate"], fact.get("value")
                    if test == "characteristic-equal" and characteristic != value:
                        return False
                    if test == "characteristic-not-equal" and characteristic == value:
                        return False
                    if test == "invertible" and characteristic > 0 and isinstance(value, int):
                        if gcd(characteristic, value) != 1:
                            return False
    return True


def assessments(subject):
    if "complexity_assessment" in subject:
        yield subject["complexity_assessment"]
    yield from subject.get("specialized_assessments", [])


def searched_without_results(subject, domain=None):
    """True when a recorded search covering every measure, and the requested domain, found nothing."""
    return any(search["outcome"] == "no-results" and "measures" not in search
               and search.get("domain") in (None, domain)
               for search in subject.get("literature_searches", []))


def check_assessment(subject, assessment, records):
    """Check the editorial evidence against an ID-indexed catalogue."""
    problems = set(assessment["core_problems"])
    for key in [*problems, *assessment["based_on"]]:
        entry = records.get(key)
        if entry is None:
            raise ValueError(f"Missing assessment record {key}")
        mapping = records.get(entry["map"])
        if not active(entry) or not (associated(subject, mapping) or built_on(subject, mapping, records)):
            raise ValueError(f"{key} is retired or belongs to a different map or object")
        if not _compatible(entry, assessment, mapping, subject, records):
            raise ValueError(f"{key} is outside the assessment scope")
        if key in problems:
            continue
        if not accepted(entry):
            raise ValueError(f"{key} must be established and accepted")
        if not any(link["problem"] in problems for link in entry.get("problems", [])):
            raise ValueError(f"{key} does not address a core problem")


def status_for(subject, records, *, domain=None, parameters=None, validated=False):
    """Return the overview or one exact specialization from a validated catalogue.

    Without a recorded judgment, applicable accepted results give unassessed. Without those either,
    the page shows nothing-known only after a recorded search found nothing, and unassessed before."""
    scope = {k: v for k, v in (("domain", domain), ("parameters", parameters)) if v is not None}
    if scope:
        review = next((a for a in assessments(subject)
                       if a.get("domain") == domain and a.get("parameters") == parameters), None)
    else:
        review = subject.get("complexity_assessment")
    if review:
        if not validated:
            check_assessment(subject, review, records)
        return review["status"]
    for entry in records.values():
        if accepted(entry):
            mapping = records.get(entry["map"])
            if associated(subject, mapping) and _compatible(entry, scope, mapping, subject, records):
                return "unassessed"
    return "nothing-known" if searched_without_results(subject, domain) else "unassessed"
