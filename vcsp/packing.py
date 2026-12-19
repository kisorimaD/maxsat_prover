"""Count possible retired supports without reference to a rewrite name.

A support is a subset of old slots. Two different labels must have
union of size at least five. A reserved unit occupies a private slot.
Only necessary conditions are used, so an upper bound is safe even if
a proposed family cannot occur in a particular formula.
"""

from functools import lru_cache
from math import comb

from .boundary import alternatives
from .frontier import frontier
from .transport import capacity
from .windows import parse_constraints


@lru_cache(None)
def shared_slots(size, triples, fours):
    """Minimum number of nonunits forced by pairwise intersections.

    Count two incidences in a common slot once for each pair of labels.
    For a fixed number of shared slots their loads are optimistically
    balanced. Every other slot can hold at most one label.
    """
    uses = 3 * triples + 4 * fours
    limit = comb(triples, 2) + 2 * triples * fours + 3 * comb(fours, 2)
    if uses <= size:
        return 0
    for shared in range(1, size + 1):
        low, high = divmod(uses - size + shared, shared)
        if low + bool(high) > triples + fours:
            continue
        if shared * comb(low, 2) + high * low <= limit:
            return shared
    return size + 1


@lru_cache(None)
def inventory(size, inside, units, cap):
    """(Lost triples, lost fours, forced nonunit slots, external nonunit).

    No support may fit inside the first 'inside' positions. 'units'
    requires a separate private unit for every four outside that part.
    An injection of labels into positions is assumed for the parent.
    """
    outside = size - inside
    result = []
    for k in range(1 if cap == 3 else size + 1):
        private = k if units else 0
        if private > outside:
            continue
        free = size - private
        maximum = min(size - k, capacity(free, 3, 4))
        if free == inside:
            maximum = 0
        if free == inside + 1:
            # All triples must use the same last slot. The remaining
            # pairs in the first part must be disjoint.
            maximum = min(maximum, inside // 2)
        for t in range(maximum + 1):
            # A four-slot set cannot contain two supports. Each triple
            # alone rules out all size-4 supersets of that triple.
            if (size - 3) * t + k > comb(size, 4) - comb(inside, 4):
                continue
            if private and comb(free, 3) <= t:
                continue
            shared = shared_slots(size, t, k)
            if shared > free:
                continue
            result.append((t, k, shared, int(t + k > outside)))
    return tuple(result)


# Derive the available tests from the synthesized projections. A test
# justified by another output grammar need not have the same limits.
WINDOWS = parse_constraints(frontier()["tests"])


@lru_cache(None)
def external_count(windows, e):
    """A small union with <=1 external name and e>=2 contains at least
    one full name. Take the union of all such full supports. It has at
    least three slots and at most e names by the parent's injection.
    """
    if e < 2:
        return 0
    if e == 2:
        return 2
    for r in range(1, e + 1):
        opts = alternatives(windows, r, r, max(3, r), e)
        if any(n < 2 for n, _ in opts):
            return 0
    return 2


@lru_cache(None)
def external_uses(windows, e, roles, minimum, unseen=0, long_slot=False):
    """Lower bound on external incidences *in the retired part*.

    Complete the pivot's support with at most unseen nonretired slots.
    Each can absorb one dirty position. They can absorb at most unseen
    names in total when all such slots are binary.
    """
    if minimum > e + unseen:
        return 0
    options = alternatives(windows, roles, roles, minimum, e + unseen)
    return min((max(d, 0 if long_slot else n, unseen) - unseen for n, d in options), default=0)
