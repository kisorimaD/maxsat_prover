"""Exact supporting hyperplane in log coordinates for a fixed family of rows."""

from fractions import Fraction as F
from math import prod

from ..formula import require_fields


def verify_dual(node, bases, rows):
    require_fields(node, {"kind", "lower", "weights"}, "tangent")
    weights = node["weights"]
    if not isinstance(weights, dict) or not weights or not weights.keys() <= rows.keys():
        raise ValueError("unrecognized tangent row")
    try:
        if not all(type(v) is str for v in [node["lower"], *weights.values()]):
            raise ValueError("expected rational multipliers")
        low = F(node["lower"])
        y = {k: F(v) for k, v in weights.items()}
    except ZeroDivisionError as exc:
        raise ValueError("invalid tangent rational") from exc
    if not 1 < low < bases[0] or min(y.values()) <= 0:
        raise ValueError("invalid tangent interval or sign")
    slope = [F(0)] * 6
    gap = F(0)
    for k, multiplier in y.items():
        gap -= multiplier
        for powers in rows[k]:
            term = multiplier * prod(x**p for x, p in zip((low, *bases[1:]), powers))
            gap += term
            for i, p in enumerate(powers):
                slope[i] += p * term
    if slope != [-1, 0, 0, 0, 0, 0] or gap <= 0:
        raise ValueError("invalid supporting tangent")
    return dict(
        scope="fixed monomial system only",
        lower=str(low),
        upper=str(bases[0]),
        gap=str(gap),
        weights=weights,
    )
