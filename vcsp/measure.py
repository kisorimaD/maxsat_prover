"""Computable features and exact mass for observed transitions.

An observed ratio alone never implies a universal time bound.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod

from .core import INF, rational, require

BASIC = {
    "m",
    "k",
    "vars",
    "literals",
    "short",
    "unit",
    "binary",
    "touch3",
    "pair4",
    "marked5",
    "has3",
    "degree3",
    "degree4",
    "degree5",
    "majority1",
    "active_units",
    "high34",
    "low3",
    "low4",
    "low_has3",
    "low_total",
    "low_units",
    "high_units",
}


def feature_vector(formula, features):
    require(set(features) <= BASIC, "unknown feature")
    items = formula.factors
    occ = Counter(l for c in items for l in c.args)
    degree = {x: occ[x] + occ[-x] for x in formula.variables}
    freq = Counter(degree.values())
    top = max(freq, default=0)
    width = Counter(len(c.args) for c in items)
    units = [c.args[0] for c in items if len(c.args) == 1]
    active = sum(degree[abs(x)] == 3 or (degree[abs(x)] == 4 and occ[x] >= 2) for x in units)
    data = dict(
        m=len(items),
        vars=len(degree),
        literals=sum(occ.values()),
        short=width[1] + width[2],
        unit=width[1],
        binary=width[2],
        degree3=freq[3],
        degree4=freq[4],
        degree5=freq[5],
        has3=int(freq[3] > 0),
        majority1=sum(max(occ[x], occ[-x]) == 1 for x in degree),
        marked5=min(2, sum(degree[abs(x)] == 5 and occ[x] >= 2 for x in units)) if top == 5 else 0,
        active_units=active,
        high34=2 * freq[3] + freq[4] if top >= 5 else 0,
        low3=freq[3] if top <= 4 else 0,
        low4=freq[4] if top <= 4 else 0,
        low_has3=int(top <= 4 and freq[3] > 0),
        low_total=len(units) if top <= 4 else 0,
        low_units=active if top <= 4 else 0,
        high_units=active if top >= 5 else 0,
    )
    if "k" in features:
        require(
            formula.profile == "minones" and formula.offset != INF and formula.offset.denominator == 1,
            "k needs an integral Min-Ones budget",
        )
        # The unknown initial k cancels when comparing two states.
        data["k"] = -int(formula.offset)
    if "touch3" in features:
        data["touch3"] = sum(any(degree[abs(x)] == 3 for x in c.args) for c in items)
    if "pair4" in features:
        slots = {v: {i for i, c in enumerate(items) if v in c.args or -v in c.args} for v in degree}
        data["pair4"] = sum(len(a | b) <= 4 for a, b in combinations(slots.values(), 2))
    return {f: data[f] for f in features}


def ratio(delta, point):
    return prod((rational(point[name]) ** e for name, e in delta.items()), start=Fraction(1))


def delta(before, after, features):
    left, right = feature_vector(before, features), feature_vector(after, features)
    return {k: right[k] - left[k] for k in features}


def rank(formula):
    return len(formula.factors), sum(len(c.args) for c in formula.factors), len(formula.variables)
