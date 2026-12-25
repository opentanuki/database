"""Regions of the coordinates of a question, and the ranges of points that they contain or meet.

A region is a list of comparisons, each between a formula in the coordinates and an integer, that must hold together.
Every formula is nondecreasing in each coordinate, so over a range of points, a box such as the ranks 9 to 99 in one
coordinate and 100 or more in another, it takes its least value at the lower corner and its greatest value at the
upper corner. A comparison therefore holds on the whole range, or at some point of it, exactly when the right corner
satisfies it. For the whole region the first test is exact, and the second is exact when the region is closed upward,
closed downward, or a box, which are the three shapes that a region may take. An upper end of a range may be
math.inf for a range without a largest point, such as the ranks of at least 2,069.
"""

import math

try:
    from .expressions import parse
except ImportError:  # loaded by its path next to expressions.py, as the site build does
    from expressions import parse

RELATIONS = ("at-most", "at-least", "exactly")


def variables(tree):
    """The names of the variables in a parsed formula."""
    if tree[0] == "variable":
        return {tree[1]}
    return set().union(*(variables(child) for child in tree[1:] if isinstance(child, tuple)))


def nondecreasing(tree):
    """Whether a parsed formula is built from variables and nonnegative numbers with +, *, min, and max alone, which
    makes it nondecreasing in each variable that takes nonnegative values."""
    op = tree[0]
    if op == "number":
        return tree[1] >= 0
    if op == "variable":
        return True
    return op in ("+", "*", "min", "max") and all(nondecreasing(child) for child in tree[1:])


def value(tree, point):
    """The value of a nondecreasing formula at a point whose coordinates may be math.inf."""
    op = tree[0]
    if op == "number":
        return tree[1]
    if op == "variable":
        return point[tree[1]]
    left, right = (value(child, point) for child in tree[1:])
    if op == "+":
        return left + right
    if op == "*":
        # a factor 0 makes the product 0 even at an infinite coordinate
        return 0 if 0 in (left, right) else left * right
    return min(left, right) if op == "min" else max(left, right)


def shape(region):
    """The shape of a region: up when every comparison is at-least, down when every one is at-most, box when each
    compares a single coordinate, and None otherwise."""
    trees = [parse(c["expression"]) for c in region]
    if all(c["relation"] == "at-least" for c in region):
        return "up"
    if all(c["relation"] == "at-most" for c in region):
        return "down"
    if all(tree[0] == "variable" for tree in trees):
        return "box"
    return None


def _corners(comparison, box):
    tree = parse(comparison["expression"])
    low = value(tree, {name: ends[0] for name, ends in box.items()})
    high = value(tree, {name: ends[1] for name, ends in box.items()})
    return low, high, comparison["relation"], comparison["value"]


def contains(region, box):
    """Whether every integer point of a box, given as the least and greatest value of each coordinate, lies in the
    region."""
    for low, high, relation, k in (_corners(c, box) for c in region):
        if not {"at-most": high <= k, "at-least": low >= k, "exactly": low == high == k}[relation]:
            return False
    return True


def meets(region, box):
    """Whether some integer point of a box lies in the region, for a region of one of the three shapes."""
    for low, high, relation, k in (_corners(c, box) for c in region):
        if not {"at-most": low <= k, "at-least": high >= k, "exactly": low <= k <= high}[relation]:
            return False
    return True


def point(values):
    """A single point as a box, for testing whether a region contains it."""
    return {name: (x, x) for name, x in values.items()}


INFINITY = math.inf
