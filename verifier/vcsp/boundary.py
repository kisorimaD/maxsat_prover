"""Independently replay consequences of complete window refusals."""

from functools import lru_cache
from itertools import product

from vcsp.core import Formula, fields, require
from vcsp.pattern import window_key

from .steps import canonical
from .windows import check_occurrence


@lru_cache(maxsize=4096)
def minima(guards, first, last, start, end, ports=None, dirty=None):
    """Enumerate pairs of counts, then try to exclude all admissible sizes.

    Rounding a positive coordinate down to 1 or a strict successor of
    a cap preserves every test comparison and can only ease t <= size.
    Therefore this small grid contains every minimal pair.
    """
    axes = [{0, 1} | {g[i] + 1 for g in guards if g[i] is not None} for i in (4, 5)]

    def allows(r, n, t):
        size = max(start, t)
        for a, b, low, high, p, d in ordered:
            if not (a <= r <= b and low <= size <= high):
                continue
            if (p is None or n <= p) and (d is None or t <= d):
                size = high + 1
        return size <= end

    ordered = sorted(guards, key=lambda g: g[2])
    possible = set()
    for n, t in product(*axes):
        if (n == 0) != (t == 0):
            continue
        if ports is not None and n > ports or dirty is not None and t > dirty:
            continue
        if any(allows(r, n, t) for r in range(first, last + 1)):
            possible.add((n, t))
    return sorted(
        (n, t) for n, t in possible if not any(a <= n and b <= t and (a, b) != (n, t) for a, b in possible)
    )


def replay(doc):
    fields(doc, "format", "tests", "block", "alternatives", "lower", "sample")
    require(doc["format"] == "vcsp-boundary-1" and type(doc["tests"]) is list, "bad boundary proof")
    guards = []
    for query in doc["tests"]:
        fields(query, "window", "exists")
        require(query["exists"] is False, "consequence needs an exhaustive negative test")
        guards.append(window_key(query["window"]))
    options = minima(tuple(guards), *window_key(doc["block"]))
    require(canonical(doc["alternatives"]) == canonical(options), "wrong joint boundary alternatives")
    lower = None
    if options:
        lower = {
            "ports": min(t[0] for t in options),
            "dirty": min(t[1] for t in options),
            "incidences": min(max(i, j) for i, j in options),
        }
    require(canonical(doc["lower"]) == canonical(lower), "incorrect boundary lower bound")
    applies = None
    sample = doc["sample"]
    if sample is not None:
        fields(sample, "input", "matches")
        f = Formula.parse(sample["input"])
        hits = sample["matches"]
        require(type(hits) is list and len(hits) == len(guards), "missing premise check")
        for query, witness in zip(doc["tests"], hits, strict=True):
            check_occurrence(f, query["window"], witness)
        applies = all(hit is None for hit in hits)
    return dict(
        status="verified",
        scope="implication",
        requires=doc["tests"],
        block=doc["block"],
        alternatives=options,
        lower=lower,
        excluded=not options,
        applies_to_sample=applies,
    )
