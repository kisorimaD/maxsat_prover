"""Synthesize residual OR gates on a boundary of at most two tail bits.

After subtracting the minimum, a monotone table has entries a,b,c,0
where 0<=b,c<=a. Divide by a unless it is zero. The two middle entries
range over a square. On each triangle search for a circuit with a common
optimal extension at each boundary row for all three corners. Scaling and
nonnegative addition then realize every table in that triangle.
"""

from itertools import combinations, product

from .core import Factor, assignments, require, truth
from .reduce import apply, lift, patch, project


def layouts():
    """Enumerate read-once tail links, and unary/binary selector heads.

    Normalize the first literal of a fresh name to be positive.
    Repetition of the same head is unnecessary for this grammar.
    """
    for size in range(2, 6):
        for second in (-1, 1, 2):
            selectors = range(1, abs(second) + 1)
            links = [(0, (1,)), (1, (second,))]
            unary = [(x * s,) for x in selectors for s in (-1, 1)]
            pool = unary + (list(product((-1, 1), (-2, 2))) if second == 2 else [])
            for heads in combinations(pool, size - 2):
                slots = links + [(-1, h) for h in heads]
                signs = [x for _, h in slots for x in h]
                if not all(-v in signs and signs.count(v) + signs.count(-v) <= 3 for v in selectors):
                    continue
                if size == 5 and not any(len(h) == 1 for h in heads):
                    continue
                yield slots, selectors


def patterns(slots, selectors):
    """For each tail assignment record which gates charge each completion."""
    return [
        [
            sum(
                1 << j
                for j, (tail, h) in enumerate(slots)
                if (tail < 0 or not mask >> tail & 1) and not any(truth(x, ones) for x in h)
            )
            for ones in assignments(selectors)
        ]
        for mask in range(4)
    ]


def realize(vertices):
    for slots, selectors in layouts():
        masks = patterns(slots, selectors)
        choices = []
        for level in range(1 << len(slots)):
            costs = [[(v & level).bit_count() for v in row] for row in masks]
            values = tuple(min(row) for row in costs)
            if values not in vertices:
                continue
            best = [
                sum(1 << i for i, n in enumerate(row) if n == value)
                for row, value in zip(costs, values, strict=True)
            ]
            choices.append((values, level, best))
        by_vertex = [[(n, b) for v, n, b in choices if v == goal] for goal in vertices]
        for (i, u), (j, v), (k, w) in product(*by_vertex):
            if not all(x & y & z for x, y, z in zip(u, v, w, strict=True)):
                continue
            if (i | j | k).bit_count() != len(slots):
                continue
            return [[t, list(h), [level >> s & 1 for level in (i, j, k)]] for s, (t, h) in enumerate(slots)]
    raise ValueError("two-tail circuit grammar exhausted")


def synthesize():
    return dict(
        format="vcsp-interfaces-1",
        regions=[realize([(1, z, z, 0), (1, 1, 0, 0), (1, 0, 1, 0)]) for z in (0, 1)],
    )


def triangle(a, b, c):
    """Nonnegative coordinates for (b/a,c/a) on the two halves of a square."""
    require(0 <= b <= a and 0 <= c <= a, "nonmonotone projected costs")
    side = int(b + c > a)
    scales = (b + c - a, a - c, a - b) if side else (a - b - c, b, c)
    return side, scales


def emit(doc, table, tails, first):
    """Instantiate a synthesized layout and discard zero coefficients."""
    x, y, z, offset = table
    side, scales = triangle(x - offset, y - offset, z - offset)
    out = []
    for tail, head, coeff in doc["regions"][side]:
        price = sum(r * s for r, s in zip(scales, coeff, strict=True))
        if not price:
            continue
        args = tuple((first + abs(x) - 1) * (1 if x > 0 else -1) for x in head)
        out.append(Factor("or", args + (tails[tail] if tail >= 0 else ()), price))
    return offset, out


def single_port(f, limit):
    """Find a bounded block with at most one external name.

    Remove one variable's links and take connected components of
    positions. A set of positions using only that port externally is
    a union of such components. In a clean state at most one isolated
    slot consists only of the port.
    """
    links = {}
    slots = []
    for i, c in enumerate(f.factors):
        names = set(map(abs, c.args))
        slots.append(names)
        for v in names:
            links.setdefault(v, set()).add(i)
    for port in (None, *sorted(links)):
        pending = set(range(len(slots)))
        while pending:
            stack = [pending.pop()]
            part = set()
            private = set()
            while stack:
                i = stack.pop()
                part.add(i)
                for v in slots[i]:
                    if v == port or v in private:
                        continue
                    private.add(v)
                    new = links[v] & pending
                    pending.difference_update(new)
                    stack.extend(new)
            if private and 2 <= len(part) <= limit:
                move = next(project(f, sorted(part), sorted(private)))
                return move
    return None


def triples(rows, lo=6, hi=8):
    """List three-role windows of 6..8 slots with <=2 nonempty tails.

    At least four slots are entirely internal. At most three can be
    units. Hence an internal slot supplies at least two of the names.
    The input has been normalized and has minimum degree three.
    """
    positions = {}
    for i, slot in enumerate(rows):
        for v in slot:
            positions.setdefault(v, set()).add(i)
    seen = set()
    for slot in rows:
        if len(slot) not in (2, 3) or any(len(positions[v]) > hi for v in slot):
            continue
        used = set.union(*(positions[v] for v in slot))
        if len(used) > hi:
            continue
        if len(slot) == 3:
            candidates = (slot,)
        else:
            pool = set(positions) if len(used) + 3 <= hi else set.union(*(rows[i] for i in used))
            candidates = (slot | {v} for v in sorted(pool - slot) if len(positions[v]) <= hi)
        for names in candidates:
            inner = tuple(sorted(names))
            if inner in seen:
                continue
            seen.add(inner)
            take = set.union(*(positions[v] for v in names))
            if lo <= len(take) <= hi and sum(bool(rows[i] - names) for i in take) <= 2:
                yield inner, tuple(sorted(take))


def tail_table(f, take, private):
    """Project the private inputs while keeping tail flags independent."""
    gates = []
    tails = []
    for i in take:
        c = f.factors[i]
        h = tuple(x for x in c.args if abs(x) in private)
        other = tuple(x for x in c.args if abs(x) not in private)
        tag = 0
        if other:
            tag = 1 << len(tails)
            tails.append(other)
        gates.append((h, tag, c.cost))
    require(len(tails) <= 2, "more than two opaque inputs")
    values = [sum(w for _, _, w in gates)] * 4
    for ones in assignments(private):
        lost = [(flag, w) for head, flag, w in gates if not any(truth(x, ones) for x in head)]
        for mask in range(4):
            value = sum(w for flag, w in lost if not mask & flag)
            values[mask] = min(values[mask], value)
    return values, tails


def tail_projection(f, doc, private, take):
    values, tails = tail_table(f, take, private)
    if len(tails) < 2:
        return next(project(f, take, private))
    cost, result = emit(doc, values, tails, max(f.variables) + 1)
    return patch(take, private, cost, result)


def match_projection(f, doc, spec):
    """Two indexed matchers on clean parents, and the general enumeration."""
    from .pattern import window_key
    from .windows import examples

    a, b, lo, hi, ports, dirty = window_key(spec)
    unary = ports is not None and ports <= 1
    if a == 1 and b >= hi and lo <= 3 and ports == 1 and dirty is None:
        return single_port(f, hi)
    if a == b == 3 and lo >= 6 and ports is None and dirty == 2:
        rows = [set(map(abs, c.args)) for c in f.factors]
        for private, take in triples(rows, lo, hi):
            return tail_projection(f, doc, private, take)
        return None
    hit = next(examples(f, spec), None)
    if hit is None:
        return None
    if unary:
        return next(project(f, hit["take"], hit["private"]))
    return tail_projection(f, doc, hit["private"], hit["take"])


def eliminate(f, config, *, audit=False):
    """Apply the first applicable projection, restoring only old labels."""
    for query in config["tests"]:
        spec = query["window"]
        move = match_projection(f, config["table"], spec)
        if move is None:
            continue
        kind = "port" if spec["ports"] is not None and spec["ports"] <= 1 else "tails"
        child = apply(f, move)
        if audit:
            from verifier.vcsp.steps import check_patch

            require(check_patch(f, move, selectors=2) == child, "bad interface projection")
        return kind, [(child, lambda ones: lift(f, move, ones))], None
    return None
