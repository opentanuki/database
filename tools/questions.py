"""Checks of question and theorem records that go beyond their schemas."""

from .checks import require
from .expressions import parse
from .regions import contains, nondecreasing, point, shape, variables

# scalar domains of a narrower type that a question over a wider type admits
NARROWER = {"field": {"finite-field"}, "integral-domain": {"field", "finite-field"},
            "commutative-unital-ring": {"integral-domain", "field", "finite-field"}}


def check_question(record):
    """The coordinates of a question are among its variables."""
    for name in record["coordinates"]:
        require(name in record["variables"], f"Coordinate {name} is not a declared variable")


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
    """A theorem's region, witness, scalar domains, and formalizations agree with the question that it answers."""
    for item in record["evidence"]:
        citation = item.get("citation", {})
        if item["role"] == "formalization":
            require(("declaration" in citation) == ("revision" in citation),
                    "Cite a finished formalization by declaration and revision, and one in progress by neither")
            require("declaration" in citation or "notes" in citation,
                    "A formalization in progress needs notes saying what remains to be proved")
    question = records[record["question"]]
    if "region" in record:
        check_region(record["region"], question)
    if "witness" in record:
        check_witness(record, question)
    allowed = {question["scalars"], *NARROWER.get(question["scalars"], ())}
    for key in record.get("domains", []):
        kind = records[key]["type"]
        require(kind in allowed, f"Domain {key} is of type {kind}, outside the question's {question['scalars']}")
