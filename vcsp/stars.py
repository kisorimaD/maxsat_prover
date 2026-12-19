"""Finite incidence observations used to select a pivot.

A star gives the two signed counts, the sign of its possible unit
position and two counts of binary positions. The last degree is a ray.
"""

from functools import lru_cache
from itertools import product

RAY = 7
CUT = 8


@lru_cache(None)
def alphabet(limit=RAY):
    result = []
    for degree in range(3, limit):
        for n in range(1, degree // 2 + 1):
            p = degree - n
            for u in (-1, 0, 1):
                for b, c in product(range(p + 1 - (u == 1)), range(n + 1 - (u == -1))):
                    result.append((p, n, u, b, c))
    for n in range(1, limit // 2 + 1):
        result.append((limit - n, n, 0, 0, 0))
    return tuple(result)


def star(positive, negative, limit=RAY):
    """Lists of widths, with the majority side first."""
    p, n = len(positive), len(negative)
    if p + n >= limit:
        k = min(n, limit // 2)
        return limit - k, k, 0, 0, 0
    return (p, n, int(1 in positive) - int(1 in negative), positive.count(2), negative.count(2))


def uncredited(key, extended):
    # A new unit can only come directly from a binary position.
    # Preserve the more conservative observation for the shorter alphabet.
    return key[:2] == (3, 1) and (key[4] > 0 if extended else key[2] != -1)


def context(remaining, extended=False):
    top = max(p + n for p, n, *_ in remaining)
    all_units = all(u != 0 for _, _, u, *_ in remaining)
    covered = not any(uncredited(k, extended) for k in remaining)
    if extended:
        marked = all(u != 0 for p, n, u, *_ in remaining if p + n == top)
        unpriced = top == 4 and all(k[:3] == (3, 1, -1) for k in remaining if sum(k[:2]) == 4)
        return top, all_units, covered, marked, unpriced
    return top, all_units, covered


def neighbours_bounded(key):
    p, n, u, b, c = key
    return b + c <= 2 and b + c + abs(u) == p + n


def two_positions(key):
    p, n, unit, _, _ = key
    return p + n - int(bool(unit)) <= 2
