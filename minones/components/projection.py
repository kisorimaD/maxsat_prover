# Adapted from weighted_maxsat_np/minones for the components profile.
"""Two deterministic covers for disjoint all-positive triples.

The first chooses which triples to project to a mixed pair. The second covers
sign requests. The choices do not remove checks from the SAT leaf.
See research-minones-projection.md.
"""

from __future__ import annotations

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb

FULL = "full3"
PAIR = "mixed2"
SMALL_Q = F("2.23512")


def full_cost(q):
    b = 1 / q
    return b**2 + 2 * b**3 + b**4 + 2 * b**5 + b**6


def pair_cost(q):
    return 1 / q + 1 / q**2


def tau(q):
    return full_cost(q) + F(3, 2) * (1 - 1 / q) * pair_cost(q)


def weights(kind, q):
    """Word prices found by an LP, then simplified symbolically."""
    if kind == PAIR:
        return {"**": (q - 1) / q**2, "+-": 1 / q**2, "-+": 1 / q**2}
    if kind != FULL:
        raise ValueError(kind)
    table = {
        (3, 0): 1,
        (2, 1): 1,
        (2, 0): q - 1,
        (1, 0): (q - 1) ** 2,
        (1, 1): q - 1,
        (1, 2): q**3 - q**2 + 1,
        (0, 0): q * (q - 1) * (q**2 - 2),
        (0, 1): q * (q - 1),
    }
    return {
        "".join(w): table[key] / q**6
        for w in product("+-*", repeat=3)
        if (key := (w.count("+"), w.count("-"))) in table
    }


def greedy(universe, candidates):
    """A greedy set cover. Inputs and outputs are local to one O(log k) packet."""
    todo = (1 << len(universe)) - 1
    chosen = []
    while todo:
        key, bits = max(candidates.items(), key=lambda pair: (todo & pair[1]).bit_count())
        if not (bits & todo):
            raise ArithmeticError("uncovered request")
        todo &= ~bits
        chosen.append(key)
    return tuple(chosen)


def bound(n, s, j, q):
    """Outer fractional cover times the total resulting inner price."""
    return (
        F(comb(n, j) * 3**j, comb(s, j) * 2**j)
        * pair_cost(q) ** j
        * full_cost(q) ** (n - j)
        * q ** (s - j)
    )


@lru_cache(maxsize=256)
def outer(n, s, q):
    """A pattern is a sequence of the omitted position, or -1 to keep all 3.

    Each nonconstant target has a unique position with the minority bit.
    Omitting either of the other positions leaves a mixed pair.
    """
    if not 0 <= s <= n:
        raise ValueError((n, s))
    j = min(range(s + 1), key=lambda h: bound(n, s, h, q))
    if j == 0:
        return 0, ((-1,) * n,)
    rows = [r for r in product((-1, 0, 1, 2), repeat=n) if r.count(-1) == n - s]
    masks = {}
    for pick in combinations(range(n), j):
        for omitted in product(range(3), repeat=j):
            pattern = [-1] * n
            for i, z in zip(pick, omitted):
                pattern[i] = z
            masks[tuple(pattern)] = sum(
                1 << h for h, row in enumerate(rows) if all(row[i] not in (-1, pattern[i]) for i in pick)
            )
    return j, greedy(rows, masks)


def choices(triples, q, width, budget=None):
    """Yield the projected blocks and the total extra number of packet bits."""
    if width < 1:
        raise ValueError(width)
    groups = [triples[i : i + width] for i in range(0, len(triples), width)]
    for counts in product(*(range(len(g) + 1) for g in groups)):
        if budget is not None and 3 * len(triples) - 2 * sum(counts) > budget:
            continue
        tables = [outer(len(g), s, q) for g, s in zip(groups, counts)]
        extra = sum(counts) - sum(j for j, _ in tables)
        for schedule in product(*(rows for _, rows in tables)):
            blocks = []
            for group, pattern in zip(groups, schedule):
                for c, i in zip(group, pattern):
                    blocks.append((FULL, c) if i == -1 else (PAIR, c[:i] + c[i + 1 :]))
            yield tuple(blocks), extra


def targets(kind):
    n = 3 if kind == FULL else 2
    for t in range(1, (1 << n) - int(kind == PAIR)):
        for request in range(1 << n):
            extra = int(n == 3 and t != 7)
            yield (t, request), t.bit_count() + request.bit_count() + extra


def accepts(word, truth, request):
    for i, letter in enumerate(word):
        if letter == "*":
            if request >> i & 1:
                return False
        elif (letter == "+") != bool(truth >> i & 1):
            return False
    return True


@lru_cache(maxsize=128)
def packet(types):
    """Only price positivity matters to the unweighted final greedy rounding."""
    tables = []
    for kind in types:
        table = []
        for (t, r), cost in targets(kind):
            allowed = tuple(w for w in weights(kind, SMALL_Q) if accepts(w, t, r))
            table.append((cost, allowed))
        tables.append(table)
    by_cost = defaultdict(dict)
    lengths = defaultdict(int)
    for batch in product(*tables):
        e = sum(value for value, _ in batch)
        bit = 1 << lengths[e]
        lengths[e] += 1
        masks = by_cost[e]
        for words in product(*(allowed for _, allowed in batch)):
            masks[words] = masks.get(words, 0) | bit
    return tuple((e, greedy(range(lengths[e]), by_cost[e])) for e in sorted(by_cost))
