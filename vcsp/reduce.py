"""Find lower-rank formulas by projection, optionally composing several patches.

A boundary with a thousand names can be small in terms of its effects on
the selected gates. We group assignments by *which inputs they decide*.
Counts and common literals suffice to recognize a single equivalent gate.
"""

from collections import defaultdict
from itertools import combinations

from .core import (
    INF,
    Factor,
    Formula,
    assignments,
    encoded,
    integer,
    rational,
    require,
    total,
)
from .measure import delta, rank, ratio


def block(f, take):
    chosen = set(take)
    return tuple(c for i, c in enumerate(f.factors) if i in chosen)


def variables(rows):
    return {abs(x) for c in rows for x in c.args}


def signatures(rows, public):
    """For each pattern of settled gates count assignments and intersect pins."""
    bits = defaultdict(int)
    for i, c in enumerate(rows):
        for x in c.args:
            bits[x if c.op == "or" else -x] |= 1 << i
    states = {0: (1, 0, 0)}
    for j, v in enumerate(public):
        nxt = {}
        for mask, (count, positive, negative) in states.items():
            for new, yes, no in (
                (mask | bits[v], positive | 1 << j, negative),
                (mask | bits[-v], positive, negative | 1 << j),
            ):
                if new in nxt:
                    old, a, b = nxt[new]
                    nxt[new] = (old + count, a & yes, b & no)
                else:
                    nxt[new] = count, yes, no
        states = nxt
    return states, bits


def surfaces(profile, rows, inner, public):
    states, bits = signatures(rows, public)
    decisions = []
    for true in assignments(inner):
        forbidden = 0
        for v in inner:
            forbidden |= bits[v if v in true else -v]
        decisions.append((forbidden, len(true) if profile == "minones" else 0))
    surfaces = {}
    for mask, (count, yes, no) in states.items():
        best = min(
            total(
                [charge]
                + [
                    c.cost
                    for j, c in enumerate(rows)
                    if bool((mask | assignment) >> j & 1) == (c.op == "and")
                ]
            )
            for assignment, charge in decisions
        )
        if best in surfaces:
            old, a, b = surfaces[best]
            count, yes, no = count + old, a & yes, b & no
        surfaces[best] = count, yes, no
    return surfaces


def patch(take, inner, cost, result=(), witness=None):
    return dict(
        take=sorted(take),
        private=sorted(inner),
        constant=encoded(cost),
        put=[g.data() for g in result],
        witness=witness,
    )


def project(f, take, inner, *, tables=0):
    """Enumerate all single-gate outputs, or a bounded dense cost table."""
    rows = block(f, take)
    ports = sorted(variables(rows) - set(inner))
    if all(c.op != "table" for c in rows):
        groups = surfaces(f.profile, rows, inner, ports)
        if len(groups) == 1:
            yield patch(take, inner, next(iter(groups)))
            return
        if len(groups) == 2:
            lo, hi = sorted(groups)
            for op, value in (("or", hi), ("and", lo)):
                if op == "and" and f.profile != "signed":
                    continue
                count, yes, no = groups[value]
                if count != 1 << (len(ports) - yes.bit_count() - no.bit_count()):
                    continue
                signs = [(v if yes >> i & 1 else -v) for i, v in enumerate(ports) if (yes | no) >> i & 1]
                args = tuple(-x if op == "or" else x for x in signs)
                if f.profile == "minones" and (hi != INF or len(args) > 3):
                    continue
                penalty = INF if hi == INF else hi - lo
                yield patch(take, inner, lo, [Factor(op, args, penalty)])
    if tables and len(ports) <= tables:
        values = []
        for mask in range(1 << len(ports)):
            ones = {v for i, v in enumerate(ports) if mask >> i & 1}
            values.append(
                min(
                    total([len(s) if f.profile == "minones" else 0] + [c.at(s | ones) for c in rows])
                    for s in assignments(inner)
                )
            )
        cost = min(values)
        if cost == max(values):
            yield patch(take, inner, cost)
        elif len(ports) <= tables:
            values = [INF if v == INF else v - cost for v in values]
            yield patch(take, inner, cost, [Factor("table", tuple(ports), values)])


def apply(f, move):
    omit = set(move["take"])
    keep = [row for i, row in enumerate(f.factors) if i not in omit]
    return Formula(
        f.profile,
        tuple(keep + [Factor(*x) for x in move["put"]]),
        total((f.offset, INF if move["constant"] is None else rational(move["constant"]))),
        f.ceiling,
    )


def windows(f, max_slots, max_inner):
    """Search incident stars, adjacent stars and intersecting constraints."""
    occurrences = defaultdict(set)
    for i, c in enumerate(f.factors):
        for v in c.args:
            occurrences[abs(v)].add(i)
    seen = set()
    for v in sorted(occurrences):
        index = occurrences[v]
        if f.profile != "minones":
            for literal in (v, -v):
                if all(
                    f.factors[i].op in ("or", "and")
                    and literal in f.factors[i].args
                    and (f.factors[i].op == "or" or len(f.factors[i].args) == 1)
                    for i in index
                ):
                    yield patch(index, [v], 0, witness=[literal])
                    break
        if 1 < len(index) <= max_slots:
            seen.add(tuple(sorted(index)))
        if max_slots >= 2:
            seen.update(combinations(sorted(index), 2))
    if max_inner >= 2:
        for c in f.factors:
            small = {abs(v) for v in c.args if len(occurrences[abs(v)]) <= max_slots}
            for a, b in combinations(sorted(small), 2):
                union = occurrences[a] | occurrences[b]
                if len(union) <= max_slots:
                    seen.add(tuple(sorted(union)))
    seen.update((i,) for i in range(len(f.factors)))
    for take in sorted(seen, key=lambda a: (len(a), a)):
        internal = sorted(x for x in variables(block(f, take)) if occurrences[x].issubset(take))
        yield take, ()
        for size in range(1, min(max_inner, len(internal)) + 1):
            for inner in combinations(internal, size):
                yield take, inner


def candidates(f, slots, private, tables=0):
    seen = set()
    for choice in windows(f, slots, private):
        moves = [choice] if type(choice) is dict else project(f, *choice, tables=tables)
        for move in moves:
            out = apply(f, move)
            if rank(out) < rank(f) and out not in seen:
                seen.add(out)
                yield move, out


def reduce(
    f, point=None, *, slots=5, private=2, tables=0, depth=1, beam=4, steps=None, enforce_decrease=True
):
    """Replan after each prefix. Intermediate steps must drop lexicographic
    rank. An initially expensive step may be paid for by a later one.
    """
    point = point or {"m": 2}
    for v in point.values():
        require(rational(v) > 0, "positive feature base required")
    integer(slots, 1, 12)
    integer(private, 1, 8)
    integer(tables, 0, 12)
    integer(depth, 1, 8)
    integer(beam, 1)
    if steps is not None:
        integer(steps)
    result = []
    history = []
    while f.offset != INF and f.factors and (steps is None or len(result) < steps):
        level = [(1, rank(f), [], f)]
        best = None
        visited = set()
        for d in range(depth):
            if steps is not None and len(result) + d >= steps:
                break
            nxt = []
            for _, _, prefix, state in level:
                for move, child in candidates(state, slots, private, tables):
                    if child in visited:
                        continue
                    visited.add(child)
                    price = ratio(delta(f, child, point), point)
                    item = (price, rank(child), prefix + [move], child)
                    if best is None or item[:2] < best[:2]:
                        best = item
                    nxt.append(item)
            level = sorted(nxt, key=lambda row: row[:2])[:beam]
            if not level:
                break
        if best is None or (enforce_decrease and best[0] >= 1):
            break
        value, _, moves, f = best
        result.extend(moves)
        history.append(dict(end=len(result), price=str(value), examined=len(visited)))
    return f, result, history


def lift(before, move, ones):
    ones = set(ones) & before.variables
    if move["witness"] is not None:
        return set(ones) | {v for v in move["witness"] if v > 0}
    return min((set(ones) | s for s in assignments(move["private"])), key=before.value)
