"""Incidence constraints shared by the Min-Ones searches."""
from fractions import Fraction
from functools import lru_cache

HEADS = (2, 3, 5, 6)
MU = Fraction(7611, 10000)


@lru_cache(None)
def universe():
    # Keep one representative per truth pattern of the two triples,
    # consequence and four disjunctions. The verifier expands all 15 bits.
    rows = []
    for bits in range(1 << 11):
        b = lambda x: bits >> (x - 1) & 1
        if (
            bits & 7
            and bits & 56
            and (not b(1) or not b(4) or b(7))
            and all(not b(x) or b(i + 8) for i, x in enumerate(HEADS))
        ):
            rows.append(bits)
    return tuple(rows)
