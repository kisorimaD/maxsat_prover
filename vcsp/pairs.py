"""Learn minimum read-once OR rewrites, without an imported catalog.

Each input slot is an opaque boundary bit with a positive, independent
penalty. The zero-cost truth function determines its antichain of required
slots, hence the whole min-plus function. A group may contain interchangeable
OR arguments only. To realize the quotient, cover the selector cube by the
required sets and search literal heads with compatible truth tables.
"""

from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product

from .core import require

SIGNS = "-0+"
HEADS = tuple("".join(h) for h in product(SIGNS, repeat=2))
FLIP = str.maketrans("-+", "+-")
POINTS = ("--", "-+", "+-", "++")


def orient(rows, signs):
    return ["".join(c if s == "+" else c.translate(FLIP) for c, s in zip(h, signs)) for h in rows]


def canonical(rows, flips=True):
    """Return canonical key and inverse binding (roles, signs, slot order)."""
    candidates = []
    for order in permutations(range(2)):
        swapped = ["".join(h[i] for i in order) for h in rows]
        for signs in POINTS if flips else ("++",):
            oriented = orient(swapped, signs)
            slots = tuple(sorted(range(len(rows)), key=lambda i: HEADS.index(oriented[i])))
            key = " ".join(oriented[i] for i in slots)
            candidates.append((key, order, signs, slots))
    # ASCII order puts '+' before '-'. Use the same signed order as the v2 format.
    return min(candidates, key=lambda a: a[0].translate(str.maketrans("-0+", "123")))


def degrees(rows):
    return tuple(sorted(sum(c != "0" for c in col) for col in zip(*rows)))


def matrices():
    for m in range(3, 10):
        for rows in combinations_with_replacement([h for h in HEADS if h != "00"], m):
            a, b = degrees(rows)
            if a < 3 or b > 5 or a + b == m:
                continue
            if any({"-", "+"} - set(col) for col in zip(*rows)):
                continue
            if canonical(rows)[0] == " ".join(rows):
                yield rows


def zero_boundary(rows):
    """Bitmasks of minimal true tails needed to get zero penalty."""
    needs = {
        sum(1 << i for i, head in enumerate(rows) if all(x != y for x, y in zip(point, head)))
        for point in POINTS
    }
    return sorted(m for m in needs if not any(n != m and m & n == n for n in needs))


def quotient(rows):
    needs = zero_boundary(rows)
    buckets = {}
    for i in range(len(rows)):
        # Equal nonempty derivatives identify the interchangeable arguments.
        signature = tuple(s ^ (1 << i) for s in needs if s >> i & 1)
        if signature:
            buckets.setdefault(signature, []).append(i)
    groups = list(buckets.values())
    reduced = {sum(1 << j for j, g in enumerate(groups) if any(s >> k & 1 for k in g)) for s in needs}
    return groups, tuple(sorted(reduced))


@lru_cache(maxsize=1024)
def realizations(size, minima):
    # A row of the selector cube must contain some minimum. For each
    # minimum choose a distinct point witnessing it exactly. Unassigned
    # points carry one or more extra requirements.
    false_sets = [
        sum(1 << i for i, p in enumerate(POINTS) if all(x != y for x, y in zip(p, h))) for h in HEADS
    ]
    found = {}
    for anchors in permutations(range(4), len(minima)):
        fixed = dict(zip(anchors, minima))
        others = [x for x in range(4) if x not in fixed]
        for extra in product(minima, repeat=len(others)):
            requirements = {**fixed, **dict(zip(others, extra))}
            states = {(0, 0): ()}
            for j in range(size):
                need = sum(1 << k for k, s in requirements.items() if s >> j & 1)
                avoid = sum(1 << k for k, s in fixed.items() if not (s >> j & 1))
                valid = [i for i, mask in enumerate(false_sets) if not (need & ~mask or mask & avoid)]
                nxt = {}
                for (a, b), prefix in states.items():
                    for i in valid:
                        degree = a + (HEADS[i][0] != "0"), b + (HEADS[i][1] != "0")
                        path = prefix + (i,)
                        if degree not in nxt or path < nxt[degree]:
                            nxt[degree] = path
                states = nxt
                if not states:
                    break
            for degree, path in states.items():
                if degree not in found or path < found[degree]:
                    found[degree] = path
    return found


def synthesize(rows, *, optional=False):
    groups, minima = quotient(rows)
    low, high = degrees(rows)
    choices = [
        (int(a > 0) + int(b > 0), indices)
        for (a, b), indices in realizations(len(groups), minima).items()
        if min(a, b) <= low and max(a, b) <= high
    ]
    if not choices and optional:
        return None
    require(choices, "no realization in selector grammar")
    return dict(minimum=len(groups), groups=groups, heads=[HEADS[i] for i in min(choices)[1]])


def catalog():
    """Emit the existing independently verifiable v2 wire format."""
    return dict(
        format="weighted-fold-v2",
        objective="maximize-reward",
        rules={" ".join(rows): synthesize(rows) for rows in matrices()},
    )


def decode(h, start=1):
    return [i if c == "+" else -i for i, c in enumerate(h, start) if c != "0"]
