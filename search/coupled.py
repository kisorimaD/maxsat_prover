"""Recover a coupled strategy from the incidence of strong witnesses."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations

HEADS = (2, 3, 5, 6)
BETA, MU = F(625, 1486), F(7611, 10000)


@lru_cache(None)
def semantics():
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
    actions = []
    for n in range(1, 4):
        for pins in combinations(range(1, 8), n):
            if 7 in pins and set(pins) - {1, 4, 7}:
                continue
            for j in range(-1, 4):
                if j >= 0 and set(pins) - {1, 4, HEADS[j]}:
                    continue
                need = sum(1 << (x - 1) for x in pins)
                if j >= 0:
                    need |= 1 << (7 + j)
                mask = sum(1 << i for i, r in enumerate(rows) if r & need == need)
                if mask:
                    actions.append((mask, pins, () if j < 0 else ((8 + 2 * j, 9 + 2 * j),)))
    return rows, actions


def recover(depth=3):
    rows, actions = semantics()
    best = {}
    for mask, pins, pairs in actions:
        if len(pins) <= depth:
            entry = (BETA ** len(pins) * MU ** len(pairs), pins, pairs)
            best[mask] = min(best.get(mask, entry), entry)
    by_row = [[m for m in best if m >> j & 1] for j in range(len(rows))]
    order = sorted(range(len(rows)), key=lambda i: len(by_row[i]))
    # A harder assignment subsumes any easier one for these positive actions.
    hard = sum(1 << j for j in order if not any(r != rows[j] and r & rows[j] == r for r in rows))

    @lru_cache(None)
    def visit(todo):
        if not todo:
            return F(0), ()
        j = next(i for i in order if todo >> i & 1)
        score, plan = F(2), ()
        for m in by_row[j]:
            price, pins, pairs = best[m]
            if price >= score:
                continue
            rest, tail = visit(todo & ~m)
            if price + rest < score:
                score, plan = price + rest, ((pins, pairs),) + tail
        return score, plan

    cost, plan = visit(hard)
    return cost, plan, dict(rows=len(rows), masks=len(best), states=visit.cache_info().currsize)
