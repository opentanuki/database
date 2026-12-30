"""Checks of question and theorem records that go beyond their schemas."""

from .checks import of_kind, require
from .expressions import approximate, parse
from .regions import contains, nondecreasing, point, shape, variables
from .values import variables as free_variables

# scalar domains of a narrower type that a question over a wider type admits
NARROWER = {"field": {"finite-field"}, "integral-domain": {"field", "finite-field"},
            "commutative-unital-ring": {"integral-domain", "field", "finite-field"}}


# a numerical slack for comparing bounds whose values are approximated, such as log2(7)
TOLERANCE = 1e-12
LOWER, UPPER = ("at-least", "exactly"), ("at-most", "exactly")


def check_question(record):
    """The coordinates of a question about a property are among its variables."""
    for name in record.get("coordinates", []):
        require(name in record["variables"], f"Coordinate {name} is not a declared variable")


def bound_value(bound):
    """The value of a bound as a float, from an integer or from a formula without variables."""
    value = bound["value"]
    if not isinstance(value, dict):
        return float(value)
    unknown = sorted(set(free_variables(parse(value["expression"]))))
    require(not unknown, f"The bound {value['expression']} uses {', '.join(unknown)}, but a constant has no variables")
    return approximate(value["expression"])


def check_bound(record, question, records):
    """The value of a bound is a real number, and no lower bound exceeds an upper bound of the same constant over a
    common scalar domain: both theorems hold over every domain, or they name a common domain."""
    value = bound_value(record["bound"])
    for _, other in of_kind(records, "T"):
        if other is record or other.get("question") != question["id"] or "bound" not in other:
            continue
        if record.get("domains") is not None and other.get("domains") is not None and not (
                set(record["domains"]) & set(other["domains"])):
            continue
        pairs = [(record, value, other, bound_value(other["bound"])),
                 (other, bound_value(other["bound"]), record, value)]
        for lower, low, upper, high in pairs:
            if lower["bound"]["relation"] in LOWER and upper["bound"]["relation"] in UPPER:
                require(low <= high + TOLERANCE,
                        f"The lower bound {low:g} of {lower['id']} exceeds the upper bound {high:g} of {upper['id']}")


def check_region(region, question):
    """Each formula of a region is nondecreasing in the coordinates alone, and the region has one of the three
    shapes whose containment the corners of a range decide."""
    coordinates = set(question["coordinates"])
    for comparison in region:
        tree = parse(comparison["expression"])
        unknown = variables(tree) - coordinates
        require(not unknown, f"Region formula {comparison['expression']} uses {', '.join(sorted(unknown))}, "
                             "which are not coordinates of the question")
        require(nondecreasing(tree), f"Region formula {comparison['expression']} is not built from coordinates and "
                                     "nonnegative numbers with +, *, min, and max alone")
    require(shape(region), "Write a region with at-least comparisons only, at-most comparisons only, or comparisons "
                           "of single coordinates")


def check_witness(record, question):
    """The bounds of a witness name variables of the question, include every coordinate, are consistent, and respect
    the least values of the variables. When failures are closed upward, a region stated beside the witness starts at
    the upper bounds of the coordinates, the least point above every possible position of the witness."""
    variables_ = question["variables"]
    bounds = record["witness"]["bounds"]
    for name, interval in bounds.items():
        require(name in variables_, f"Witness bound for undeclared variable {name}")
        require(variables_[name]["minimum"] <= interval["at_least"] <= interval["at_most"],
                f"Witness bounds for {name} are empty or below the least value of the variable")
    for name in question["coordinates"]:
        require(name in bounds, f"Witness gives no bounds for the coordinate {name}")
    if "region" not in record or "upward_closure" not in question:
        return
    corner = {name: bounds[name]["at_most"] for name in question["coordinates"]}
    require(shape(record["region"]) == "up", "The region of a witness with upward closure must be closed upward")
    require(contains(record["region"], point(corner)), "The region misses the upper corner of the witness bounds")
    for name, x in corner.items():
        if x > variables_[name]["minimum"]:
            below = {**corner, name: x - 1}
            require(not contains(record["region"], point(below)),
                    "The region reaches below the upper corner of the witness bounds")


def proved_formally(record):
    """Whether a theorem is proved in a formalization: its evidence cites the declaration that proves it together
    with the revision that contains the proof, while a formalization in progress is cited without them."""
    return any(item["role"] == "formalization" and {"declaration", "revision"} <= item.get("citation", {}).keys()
               for item in record["evidence"])


def check_theorem(record, records):
    """A theorem's verdict and region or its bound, its witness, scalar domains, and formalizations agree with the
    question that it answers."""
    for item in record["evidence"]:
        citation = item.get("citation", {})
        if item["role"] == "formalization":
            require(("declaration" in citation) == ("revision" in citation),
                    "Cite a finished formalization by declaration and revision, and one in progress by neither")
            require("declaration" in citation or "notes" in citation,
                    "A formalization in progress needs notes saying what remains to be proved")
    question = records[record["question"]]
    if question.get("kind", "property") == "value":
        require("bound" in record, "A theorem on a question about a value states a bound rather than a verdict")
        check_bound(record, question, records)
    else:
        require("verdict" in record, "A theorem on a question about a property states a verdict rather than a bound")
    if "region" in record:
        check_region(record["region"], question)
    if "witness" in record:
        check_witness(record, question)
    allowed = {question["scalars"], *NARROWER.get(question["scalars"], ())}
    for key in record.get("domains", []):
        kind = records[key]["type"]
        require(kind in allowed, f"Domain {key} is of type {kind}, outside the question's {question['scalars']}")
