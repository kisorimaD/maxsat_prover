"""Lift an existential observation to a measured feature of a formula."""

from fractions import Fraction

from verifier.vcsp.counts import mode_limit, split, validate_left

from .core import INF
from .embedding import matches
from .measure import delta, ratio
from .windows import examples


def supports(f, spec):
    if "window" in spec:
        return sorted({tuple(w["take"]) for w in examples(f, spec["window"])})
    return sorted({tuple(sorted(w["positions"])) for w in matches(f, spec["pattern"], spec["outside"])})


def disjoint(rows, cap):
    """Select a maximum slot-disjoint subfamily up to a fixed cap."""
    chosen = []
    best = []

    def visit(cursor, busy):
        if len(chosen) > len(best):
            best[:] = chosen
        for i in range(cursor, len(rows)):
            if len(best) == cap or len(rows) - i + len(chosen) <= len(best):
                break
            if busy.isdisjoint(rows[i]):
                chosen.append(i)
                visit(i + 1, busy.union(rows[i]))
                chosen.pop()

    visit(0, set())
    return best


def count(f, spec, mode, cap=None):
    validate_left(spec, f.profile)
    mode_limit(mode, cap)
    rows = supports(f, spec)
    used = disjoint(rows, cap) if mode == "disjoint" else None
    size = len(used) if used is not None else len(rows)
    return dict(
        supports=[list(row) for row in rows], used=used, value=size if cap is None else min(size, cap)
    )


class Scores:
    """A local cache for a single measure and library."""

    def __init__(self, f, entries, point):
        self.basic, self.custom, self.prices = split(point, {item["id"]: item for item in entries}, f.profile)
        self.records = {}

    def counts(self, f):
        if not self.custom:
            return {}
        if f not in self.records:
            self.records[f] = {key: count(f, *args) for key, args in self.custom.items()}
        return self.records[f]

    def evidence(self, f):
        return dict(counts=self.counts(f)) if self.custom else {}

    def price(self, f, g):
        if g.offset == INF:
            return Fraction(0)
        change = delta(f, g, self.basic)
        if self.custom:
            old, new = self.counts(f), self.counts(g)
            change.update({k: new[k]["value"] - old[k]["value"] for k in self.custom})
        return ratio(change, self.prices)
