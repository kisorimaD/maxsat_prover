"""Certify a lower bound for reweighting one fixed upper-bound system.

For t=log(new/centre) and any effect v, price_new >= price_c*(1+v.t).
A nonnegative linear combination cancels the nuisance coefficients.
No numerical optimizer, logarithm or floating-point arithmetic is used.
"""

from fractions import Fraction
from math import prod

from vcsp.core import fields, integer, rational, require

from .bounds import replay_weighted


def replay(doc):
    fields(doc, "format", "policy", "cuts", "lower")
    require(doc["format"] == "vcsp-tangents-1", "unknown lower bound format")
    policy = doc["policy"]
    replay_weighted(policy)
    point = policy["point"]
    (counter,) = set(point) - {"m", "degree3", "degree4"}
    names = ["m", "degree3", counter] + (["degree4"] if "degree4" in point else [])
    centre = [rational(point[name]) for name in names]
    gradient = [Fraction(0) for _ in names]
    remainder = Fraction(0)
    require(type(doc["cuts"]) is list and doc["cuts"], "no supporting inequalities")
    for item in doc["cuts"]:
        fields(item, "address", "multiplier")
        i, j, *tail = map(integer, item["address"])
        node = policy["tree"]["phases"][i]["tests"][j]
        if "alternatives" in node:
            (k,) = tail
            node = node["alternatives"][k]
        else:
            require(not tail, "unknown refinement")
        factor = rational(item["multiplier"])
        require(factor > 0, "negative multiplier")
        remainder += factor
        for effect in node["worst"]:
            price = factor * prod(v**exponent for v, exponent in zip(centre, effect, strict=True))
            remainder -= price
            for index, coefficient in enumerate(effect):
                gradient[index] += coefficient * price
    require(gradient[0] == -1 and not any(gradient[1:]), "inexact elimination of feature prices")
    lower = centre[0] * (1 - remainder)
    require(rational(doc["lower"]) == lower > 1, "overstated or trivial lower bound")
    # Use short rational endpoints in the report. The artifact has the
    # exact unrounded bound and a checkable multiplier for every term.
    scale = 10**12
    return dict(
        status="verified",
        scope="fixed-effect-system",
        cuts=len(doc["cuts"]),
        lower=str(Fraction(int(scale * lower), scale)),
        upper=str(centre[0]),
        grid=scale,
        gap_units=int(-(-(centre[0] - lower) * scale // 1)),
    )
