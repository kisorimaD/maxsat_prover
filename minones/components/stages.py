# Adapted from weighted_maxsat_np/minones for the components profile.
import heapq
from collections import defaultdict
from dataclasses import dataclass, replace
from functools import lru_cache
from itertools import combinations, product

from ..solve import require


def joint(first, second, mates):
    """Two active triples share a marked edge. A branch fixes the listed ones."""
    x, z, a = first
    v, w, b = second
    y = mates[x]
    require(v in (x, y))

    def split(t, u):
        return [(t,), (mates[t], u)]

    if v != x:
        if w == z:
            return joint((z, x, a), (z, y, b), mates)
        options = [(x,) + f for f in split(w, b)] + [(y,) + f for f in split(z, a)]
        if w != mates[z]:
            options.append((x, y, mates[z], mates[w]))
        return "opposite", options
    if w == z:
        require(a != b)
        name = "same"
        extra = [(z,), (mates[z], a, b)]
    elif a == b:
        name = "one-free"
        extra = [(a,), (z, w)]
    elif w == mates[z]:
        name = "twisted"
        extra = [(z, w), (z, b), (w, a)]
    else:
        name = "separate"
        extra = [l + r for l in split(z, a) for r in split(w, b)]
    return name, [(x,)] + [(y,) + f for f in extra]


def links(triples, active, mates, pairs):
    # The unselected links already have their free label in the final J.
    chosen = {row[2]: row for row in active}
    by = {}
    edges = {}

    def key(x):
        return min(x, mates[x])

    for x, z, a in chosen.values():
        for u, v in ((x, z), (z, x)):
            if u in by:
                flag, options = joint((u, *by[u]), (u, v, a), mates)
                return flag, [(on, ()) for on in options]
            by[u] = (v, a)
        cut = tuple(sorted((key(x), key(z))))
        if cut in edges:
            require(by[mates[x]][0] == mates[z])
            flag, options = joint((x, z, a), (mates[x], *by[mates[x]]), mates)
            require(flag == "opposite" and len(options) == 4)
            return "parallel", [(on, ()) for on in options]
        edges[cut] = a
    # Degree <=2 on the marked-pair graph. Find any 3-edge simple path.
    for a, c, i in chosen.values():
        b, d = mates[a], mates[c]
        if b not in by or d not in by:
            continue
        e, j = by[b]
        g, k = by[d]
        if key(e) != key(g):
            raise ValueError("path requires more than three active pairs")
    # No simple path of 3 edges. Nontrivial components are an edge, a wedge, a triangle.
    blocks = [("triple", c) for c in triples]
    used = set()
    for a, b in pairs:
        if a in used or a not in by or b not in by:
            continue
        c, g = by[a]
        e, h = by[b]
        d, f = mates[c], mates[e]
        labels = (a, b, c, d, e, f, g, h)
        if d in by:
            require(by[d][0] == f)
            blocks.append(("cycle", labels + (by[d][1],)))
        else:
            require(f not in by)
            blocks.append(("wedge", labels))
        used.update(labels[:6])
    for a, c, e in chosen.values():
        if a in used:
            require(c in used)
            continue
        row = (a, mates[a], c, mates[c], e)
        blocks.append(("link", row))
        used.update(row[:4])
    blocks.extend(("pair", pair) for pair in pairs if pair[0] not in used)
    require(sum(len(S) for _, S in blocks) == len({x for _, S in blocks for x in S}))
    return "terminal", tuple(blocks)


SCOPES = {
    "pair": (2, ((0, 1),)),
    "triple": (3, ((0, 1, 2),)),
    "link": (5, ((0, 1), (2, 3), (0, 2, 4))),
    "wedge": (8, ((0, 1), (2, 3), (4, 5), (0, 2, 6), (1, 4, 7))),
    "cycle": (9, ((0, 1), (2, 3), (4, 5), (0, 2, 6), (1, 4, 7), (3, 5, 8))),
    "exclusive": (3, ((0, 1, 2),)),
}


def submasks(mask):
    s = mask
    while s:
        yield s
        s = (s - 1) & mask
    yield 0


@lru_cache(maxsize=10)
def word_sets(name, source):
    """For each word enumerate at most 2^n pairs (assignment, request)."""
    n, clauses = SCOPES[name]
    words = source(name)
    out = []
    for word in sorted(words):
        plus = sum(1 << j for j, t in enumerate(word) if t == "+")
        pinned = sum(1 << j for j, t in enumerate(word) if t != "*")
        free = ((1 << n) - 1) ^ pinned
        targets = []
        for rest in submasks(free):
            truth = plus | rest
            if name == "exclusive" and truth.bit_count() != 1:
                continue
            if any(not any(truth >> v & 1 for v in c) for c in clauses):
                continue
            for asked in submasks(pinned):
                targets.append((truth.bit_count() + asked.bit_count(), (truth << n) | asked))
        if targets:
            out.append((word, targets))
    return out


@lru_cache(maxsize=128)
def packet(types, source):
    """Greedy rounding by cost, with a lazy heap for the two largest blocks."""
    tables = defaultdict(list)
    index = defaultdict(dict)
    for combo in product(*(word_sets(name, source) for name in types)):
        words = tuple(word for word, targets in combo)
        covered = defaultdict(int)
        for row in product(*(targets for word, targets in combo)):
            cost = sum(v for v, code in row)
            signature = tuple(code for v, code in row)
            idx = index[cost]
            j = idx.setdefault(signature, len(idx))
            covered[cost] |= 1 << j
        for e, mask in covered.items():
            tables[e].append((words, mask))
    result = []
    for cost in sorted(tables):
        masks = tables[cost]
        todo = (1 << len(index[cost])) - 1
        queue = [(-mask.bit_count(), j) for j, (_, mask) in enumerate(masks)]
        heapq.heapify(queue)
        cover = []
        while todo:
            bound, j = heapq.heappop(queue)
            words, mask = masks[j]
            now = (todo & mask).bit_count()
            if now == -bound:
                require(now > 0)
                cover.append(words)
                todo &= ~mask
            elif now:
                heapq.heappush(queue, (-now, j))
        result.append((cost, tuple(cover)))
    return tuple(result)


@dataclass(frozen=True)
class State:
    todo: tuple
    active: tuple = ()
    closed: tuple = ()  # Per stage, (permanent pairs, triples with optional free labels).
    private: tuple = ()
    solo: tuple = ()

    def pairs(self):
        return self.active + self.private + tuple(p for group, links in self.closed for p in group)

    def minimum(self):
        return len(self.pairs()) + len(self.solo)


def initial(f):
    return State(tuple(c for c in f if c[0] > 0 and len(c) == 3))


def marks(pairs):
    return {i: j for a, b in pairs for i, j in ((a, b), (b, a))}


def local(st):
    """Classify a stage. Returns a name, moves and a multiplicative potential factor."""
    T, P = st.todo, st.active

    def move(on=(), new=(), fixed=(), solo=()):
        on = frozenset(on)
        active = tuple(sorted([p for p in P if on.isdisjoint(p)] + [tuple(sorted(p)) for p in new]))
        mates = marks(active + fixed)
        require(len(active) <= 3 and len(mates) == 2 * (len(active) + len(fixed)))
        pending = tuple(
            c for c in T if on.isdisjoint(c) and c not in solo and not any(mates.get(x) in c for x in c)
        )
        return on, replace(
            st, todo=pending, active=active, private=st.private + fixed, solo=st.solo + solo
        )

    if P:
        mates = marks(P)
        by_label = {}
        left = []
        for c in T:
            hit = [x for x in c if x in mates]
            if not hit:
                left.append(c)
            elif len(hit) == 1:
                (x,) = hit
                ab = tuple(z for z in c if z != x)
                return "one", (move((x,)), move((mates[x],), (ab,)))
            elif len(hit) == 2:
                a = next(x for x in c if x not in mates)
                by_label[a] = (*hit, a)
        # All edges, even when the free label occurs in a disjoint pending triple.
        selected = tuple(by_label.values())
        rule, rows = links([], selected, mates, P)
        if rule != "terminal":
            require(rule in ("same", "separate", "twisted", "parallel"))
            return rule, tuple(move(on) for on, add in rows)
        closed = replace(st, todo=tuple(left), active=(), closed=st.closed + ((P, selected),))
        return "close", ((frozenset(), closed),)
    if not T:
        return "finish", ()
    where = defaultdict(list)
    double = {}
    for c in T:
        for x in c:
            where[x].append(c)
        for ab in combinations(c, 2):
            if ab in double:
                v, w = double[ab], next(x for x in c if x not in ab)
                return "shared-two", (move(new=(ab,)), move((v, w)))
            double[ab] = next(x for x in c if x not in ab)

    def tail(x, c):
        return tuple(v for v in c if v != x)

    for x, group in where.items():
        if len(group) >= 3:
            return "star", (move((x,)), move(new=tuple(tail(x, c) for c in group[:3])))
    return "sparse", ()
