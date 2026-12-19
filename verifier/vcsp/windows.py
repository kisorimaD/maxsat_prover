"""Check explicit window witnesses or exhaust the complete domain."""

from itertools import combinations

from vcsp.core import Formula, fields, integer, rational, require
from vcsp.measure import delta, ratio
from vcsp.pattern import validate_window as validate

from .steps import check_patch


def positions(f, roles, spec):
    inside = set(roles)
    selected = []
    boundary = set()
    dirty = 0
    for i, gate in enumerate(f.factors):
        names = set(map(abs, gate.args))
        if names.isdisjoint(inside):
            continue
        selected.append(i)
        if not names <= inside:
            dirty += 1
            boundary.update(names - inside)
    if not spec["slots"][0] <= len(selected) <= spec["slots"][1]:
        return None
    if spec["ports"] is not None and len(boundary) > spec["ports"]:
        return None
    if spec["dirty"] is not None and dirty > spec["dirty"]:
        return None
    return selected


def occurrence(f, spec):
    validate(spec)
    lo, hi = spec["roles"]
    for k in range(lo, min(hi, len(f.variables)) + 1):
        for vs in combinations(sorted(f.variables), k):
            take = positions(f, vs, spec)
            if take is not None:
                return dict(private=list(vs), take=take)
    return None


def check_occurrence(f, spec, hit):
    validate(spec)
    if hit is None:
        require(occurrence(f, spec) is None, "window present")
    else:
        fields(hit, "private", "take")
        roles = hit["private"]
        require(
            type(roles) is list
            and all(integer(v, 1) in f.variables for v in roles)
            and roles == sorted(set(roles))
            and spec["roles"][0] <= len(roles) <= spec["roles"][1],
            "unexpected internal names",
        )
        require(
            type(hit["take"]) is list
            and all(integer(i) >= 0 for i in hit["take"])
            and positions(f, roles, spec) == hit["take"],
            "invalid window",
        )


def replay(doc, *, source=None):
    fields(doc, "format", "input", "query", "witness", "point", "price", "patch", "output")
    require(doc["format"] == "vcsp-window-1", "unknown window")
    f = Formula.parse(doc["input"])
    require(source is None or f == source, "input changed")
    query = doc["query"]
    fields(query, "window", "exists")
    hit = doc["witness"]
    require(query["exists"] is (hit is not None), "observation polarity")
    check_occurrence(f, query["window"], hit)
    result = f
    if doc["patch"] is not None:
        step = doc["patch"]
        require(hit and all(step[k] == v for k, v in hit.items()), "projection on another window")
        result = check_patch(f, step, selectors=2)
    require(result == Formula.parse(doc["output"]), "wrong window residual")
    point = doc["point"]
    require(type(point) is dict and point and all(rational(x) > 0 for x in point.values()), "invalid price")
    cost = ratio(delta(f, result, point), point)
    require(rational(doc["price"]) == cost and (doc["patch"] is None or cost < 1), "wrong window effect")
    return dict(
        status="verified",
        scope="one-instance",
        exists=hit is not None,
        projected=doc["patch"] is not None,
        price=str(cost),
    )
