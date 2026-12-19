"""Independent finite checks on simultaneous supports of erased labels."""

from functools import lru_cache
from itertools import combinations, combinations_with_replacement

from .boundary import minima
from .transport import packing


@lru_cache(None)
def shared_slots(size, threes, fours):
    """Enumerate all sorted slot-load sequences of the required sum."""
    degrees = (3,) * threes + (4,) * fours
    # From |a union b| >= 5 get a budget for pairs in a common slot.
    allowed = sum(a + b - 5 for a, b in combinations(degrees, 2))
    answer = size + 1
    for counts in combinations_with_replacement(range(len(degrees) + 1), size):
        if sum(counts) != sum(degrees):
            continue
        if sum(i * (i - 1) // 2 for i in counts) > allowed:
            continue
        answer = min(answer, sum(i > 1 for i in counts))
    return answer


@lru_cache(None)
def allocations(available, inside, private_units, cap):
    """Expand simultaneous loss counts from the incidence predicates.

    Use the actual subsets for capacities and an independent search
    for the maximum family of triples with restricted intersection.
    """
    slots = tuple(range(available))
    allowed = [s for s in combinations(slots, 4) if max(s) >= inside]
    extension_count = max(0, available - 3)
    results = []
    for triples in range(available + 1):
        for fours in range(available - triples + 1):
            if fours and cap < 4:
                continue
            if triples * extension_count + fours > len(allowed):
                continue
            free = available - fours if private_units else available
            if free < inside or triples > (packing(free) if free <= 7 else free):
                continue
            if triples and (free == inside or free == inside + 1 and 2 * triples > inside):
                continue
            if private_units and fours and len(list(combinations(range(free), 3))) <= triples:
                continue
            joint = shared_slots(available, triples, fours)
            if joint > free:
                continue
            # At least one outside position per hidden label. A shared
            # one is needed when there are fewer positions than labels.
            clash = int(available - inside < triples + fours)
            results.append((triples, fours, joint, clash))
    return tuple(results)


@lru_cache(None)
def crossings(guards, retired):
    """Two distinct old slots cannot use only a single name. If all
    but one name are private, their supports are a nonempty union of
    3..retired positions with at most one external name.
    """
    if retired < 2:
        return 0
    if retired == 2:
        return 2
    for size in range(3, retired + 1):
        if minima(guards, 1, size, size, size, ports=1):
            return 0
    return 2


@lru_cache(None)
def external_incidences(guards, retired, degree, pivot_unit, other, remaining=()):
    """Try all support sizes of the assigned name and full labels.
    For each applicable refusal, an external name or a dirty slot must
    exceed its cap. Reject an incidence count only if it cannot pass.
    """
    count = 1 + other
    sizes = [
        v
        for v in range(count, retired + len(remaining) + 1)
        if v >= degree and (other < 2 or v - pivot_unit >= 5)
    ]
    if not sizes:
        return 0
    feasible = []
    for m in sizes:
        for n, t in minima(guards, count, count, m, m):
            dirty = max(0, t - len(remaining))
            names = 0 if any(w > 2 for w in remaining) else max(0, n - len(remaining))
            feasible.append(max(names, dirty))
    return min(feasible, default=0)
