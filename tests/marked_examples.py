"""Directed and random incidence examples for the marked Priority envelope."""
from functools import lru_cache
from itertools import combinations


def regular_core(neighbours):
    # A directed circulant graph. Each variable has two occurrences of
    # either sign and the consecutive arcs give a saturating matching.
    return [(-v, neighbours[(j+k) % len(neighbours)])
            for j, v in enumerate(neighbours) for k in (1, 2)]


def five_slots(widths, units=0):
    neighbours = list(range(2, 2+sum(w-1 for w in widths)+units))
    rows = regular_core(neighbours)
    labels = iter(neighbours)
    for sign, width in zip((1, 1, 1, -1, -1), widths):
        rows.append((sign, *(next(labels) for _ in range(width-1))))
    rows.extend((v,) for v in labels)
    return tuple((row, 2**(3*j)+1) for j, row in enumerate(rows))


def collision(unit):
    # The binary pair (x or y), (-x or y) makes y a better centre
    # than x even though x has the smaller number. Vertex 6 can have
    # a repeated-sign unit, taking priority over both.
    rows = [(1, 2), (1, 3), (1, 4), (-1, 2), (-1, 5)]
    for edge in regular_core(list(range(2, 7))):
        if edge != (-5, 2):
            rows.append(tuple(-2 if abs(v) == 2 else v for v in edge))
    if unit:
        rows.append((6,))
    return tuple((c, i+1) for i, c in enumerate(rows))


def ring(start, n):
    return [(-v, start+(v-start+1) % n) for v in range(start, start+n)]


def core():
    return ring(10, 6)+[(v, v+3) for v in range(10, 13)]


def isolated(unit, external, last):
    # Three ways to erase the third occurrence of the forced triple.
    rows = [(-1, 2), (1, -11), (1, -12)]
    if not unit:
        rows.extend([(1, -2), (2, -10)])
    elif external:
        rows.extend([(-2,), (2, -10), (1, -13)])
    else:
        rows.extend([(-2,), (1, 2, -10)])
    if last:
        rows.append((-14, -15) if external else (-13, -14, -15))
    return rows + core()


def high_contact(six=False, wide=False):
    # Both triples disappear on the left. Only at degree six can
    # their shared position itself contain the pivot.
    rows = [(-1,), (1, 2), (1, 3), (1, -2, -10), (1, -3, -11)]
    if wide:
        rows[1] += (-12,)
    rows.append((1, 2, 3) if six else (2, 3))
    return rows + core()


def marked_neighbour(rows):
    # 10 has only negative occurrences in the core. Losing its
    # positive contact in a ternary makes its positive unit rare.
    return rows + [tuple(-10 if abs(v) == 10 else v for v in c) for c in core()]


def cubic(binary):
    # The rare neighbour 4 has an old unit. Its other position
    # leaves a binary, with no additional unit credit.
    neighbours = (2, 3) if binary == 2 else (2, 3, 5)
    n = len(neighbours)
    rows = [(1, 2), (1, *neighbours[1:]), (-1, 4), (4,), (-4, 10, 11+n)]
    for i, v in enumerate(neighbours):
        rows.extend([(v, 11+i), (-v, 12+i+n)])
    return rows + ring(10, 2*n+2)


def redirected(wide=False):
    # Centre 1 redirects to 2. Deleting the two positive positions
    # eliminates the four vertices of the complete graph on 1,3,4,5.
    rows = [(-1, 2, 3), (2, 4, 5), (-2, 6), (1, 4), (1, 5), (3, -4), (-3, -5),
            (6, 10), (-6, 13)]
    if wide:
        rows[1] += (7,)
        rows += [(7, 11), (-7, 14)]
    else:
        rows.append((11, 14))
    return rows + ring(10, 6) + [(12, 15)]


def saturated(count):
    # All available positions have at least two disappearing neighbours.
    if count == 4:
        rows = [(1, 2, -3), (1, 4, -5), (1, -2, -4, 10), (2, 5), (3, 4), (3, 5)]
    else:
        rows = [(1, -2, -3), (1, -4, -5), (1, -6, -7, 10),
                (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 5, 6)]
    return [(-1,), *rows, *((-v,) for v in range(10, 15)),
            *((v, 10+(v+1) % 5) for v in range(10, 15)), (11, 13), (12, 14)]


def packings():
    """All labelled packings of six or seven triples on seven positions.

    The centre has three positive positions numbered 0,1,2 and a
    separate negative unit. A triple can use two of those positions.
    """
    slots = [frozenset(s) for s in combinations(range(7), 3) if s != (0, 1, 2)]

    def extend(family, eligible):
        if len(family) >= 6:
            rows = [(1,) if i < 3 else () for i in range(7)]
            for variable, locations in enumerate(family, 2):
                for j, site in enumerate(sorted(locations)):
                    rows[site] += (variable if j else -variable,)
            yield len(family), [(-1,), *rows]
        for i, block in enumerate(eligible):
            rest = [t for t in eligible[i+1:] if len(t & block) <= 1]
            yield from extend(family+[block], rest)

    yield from extend([], slots)


def separated(count, rng):
    """Bias sampling towards actual branches after the small-pair exclusion.

    Draw each variable's entire support at once. All pairs must occupy
    at least five positions. Signs and weights can still trigger cleanup.
    """
    # dPQ has P majority and Q minority slots. A suffix u reserves
    # a private negative unit in one of the minority slots.
    d21, d21u, d22 = (2, 1, 0), (2, 1, 1), (2, 2, 0)
    d31, d31u, d32 = (3, 1, 0), (3, 1, 1), (3, 2, 0)
    d41, d41u = (4, 1, 0), (4, 1, 1)
    d51, d51u, d42, d33 = (5, 1, 0), (5, 1, 1), (4, 2, 0), (3, 3, 0)
    families = [
        (d21, d21, d21), (d21, d21u, d21), (d22, d22, d31u), (d22, d22, d22),
        (d31u, d21, d21u), (d31u, d21, d21), (d22, d21, d21u), (d22, d31u, d21),
        (d22, d31u, d21u), (d31, d21, d22), (d31, d31, d21u), (d31, d21, d21),
        (d31, d31, d31), (d41, d31, d21), (d41, d41, d21u), (d32, d32, d41),
        (d32, d41, d21), (d32, d22, d21), (d32, d31u, d31u), (d41u, d21, d22),
        (d41u, d21, d21u), (d41u, d31u, d22), (d51, d31u, d22), (d51u, d31, d21),
        (d42, d31, d21), (d33, d41, d21)]

    @lru_cache(None)
    def supports(m, degree):
        return [frozenset(c) for c in combinations(range(m), degree)]

    def draw():
        family = rng.choice(families)
        others = family if rng.random() < .25 else family[1:]
        n = rng.randrange(5, 13)
        kinds = [family[0]]+[rng.choice(others) for _ in range(1, n)]
        private = sum(k for _, _, k in kinds)
        total = sum(p+q-k for p, q, k in kinds)
        m = total//rng.choice([2, 2, 2, 3, 3, 4])+rng.randrange(-1, 2)
        m = min(18, max(7-private, n-private, 6, m))
        groups, previous = [[] for _ in range(m)], []
        for i, (p, q, unit) in enumerate(kinds, 1):
            degree = p+q-unit
            for attempt in range(32):
                if attempt < 10 and rng.random() < .65:
                    order = sorted(range(m), key=lambda j: rng.random()*(len(groups[j])+1))
                    chosen = frozenset(order[:degree])
                else:
                    chosen = rng.choice(supports(m, degree))
                if all(len(chosen | old)+unit+other >= 5 for old, other in previous):
                    break
            else:
                return
            previous.append((chosen, unit))
            literals = sorted(chosen)
            rng.shuffle(literals)
            x = rng.choice((i, -i))
            for j, site in enumerate(literals):
                groups[site].append(-x if j < q-unit else x)
            if unit:
                groups.append([-x])
        if all(groups):
            rng.shuffle(groups)
            return tuple((tuple(c), rng.choice((1, 1, 1, 2, 3, 5))) for c in groups)

    for i in range(count):
        for _ in range(256):
            rows = draw()
            if rows is not None:
                yield rows
                break
        else:
            raise RuntimeError(f"could not sample separated supports at index {i}")


def directed():
    def weighted(rows):
        return tuple((c, 1 << i) for i, c in enumerate(rows))

    yield "guard", weighted([(1, 2, 10), (1, 2, 11), (1, -2, 12), (-1,), (-1, 13)] + core())
    yield "five-32/4/2", weighted(marked_neighbour([(1, 10, 11), (1, 12), (1, 13), (-1,), (-1, 14), (10,)]))
    yield "five-32/3/2/widths=223,22", weighted(marked_neighbour([(1, 10, -11), (1, -12), (1, -13),
                                                             (-1, 10), (-1, -14)]))
    yield "singleton-branch/7/1/wide/lost=4,0", weighted(saturated(4))
    yield "singleton-branch/8/1/wide/lost=6,1", weighted(saturated(6))
    for count, rows in packings():
        part = f"wide/lost={count},{7-count}" if any(len(c) > 3 for c in rows[1:4]) else "three-ternaries"
        yield "singleton-branch/8/1/"+part, weighted(rows)
    for last in (0, 1):
        for unit, external in ((False, False), (True, False), (True, True)):
            yield f"four-rare/5/2/last={last}/isolated-triple", weighted(isolated(unit, external, last))
    yield "five-singleton/6/1/two-long", weighted(high_contact())
    yield "five-singleton/6/1/many-long", weighted(high_contact(wide=True))
    yield "large-unit/6/1/many-long", weighted(high_contact(six=True))
    for d in (6, 7):
        yield f"cubic-branch/{d}/2/binary", weighted(cubic(8-d))
        yield f"cubic-branch/{d}/2/no-binary", weighted(redirected(wide=d == 7))
