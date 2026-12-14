# Adapted from weighted_maxsat_np/minones for the components profile.
"""Min-Ones 3-SAT via components of the positive triple intersection graph.

The default leaf is a small exact solver. The 2.308^k and 2.2352^k theoretical
bounds use a subexponential SAT leaf. See research-minones-components.md.
"""

from __future__ import annotations

import sys
from collections import Counter, defaultdict
from dataclasses import dataclass, replace
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import prod

from .. import solve as base
from . import projection as proj
from . import sat_leaf, stages
from . import support as alg

require = base.require
Q = F("2.30799")
MU = 1 / (Q - 1)
B = 1 / Q
ALPHA = F(".702346")
LINK = F(".559306")
TAU = proj.tau(Q)
L1 = F(".9534")
L2 = F(".98249")
R = B / MU
ETA1 = L2 - R * (L2 - L1)
ETA2 = L2 - R**2 * (L2 - L1)


@dataclass(frozen=True)
class Node:
    st: stages.State
    sparse: bool = False
    waiting: tuple = ()
    # Up to two one-contact moves. Their all-true path leaves a vertex of degree <=1.
    direct: tuple = ()
    # A cycle path with one or two active pairs, or an immediate close/parallel.
    special: bool = False


def graph(triples):
    """Only invoked after the linearity and incidence <=2 tests."""
    seen = defaultdict(list)
    for c in triples:
        for x in c:
            seen[x].append(c)
    G = {c: {} for c in triples}
    for x, row in seen.items():
        require(len(row) <= 2)
        if len(row) == 2:
            a, d = row
            require(d not in G[a])
            G[a][d] = G[d][a] = x
    return G


def separate(triples):
    G = graph(triples)
    rest = set(triples)
    groups = []
    for c in triples:
        if c not in rest:
            continue
        todo = [c]
        rest.remove(c)
        part = []
        while todo:
            d = todo.pop()
            part.append(d)
            for e in G[d]:
                if e in rest:
                    rest.remove(e)
                    todo.append(e)
        groups.append(tuple(sorted(part)))
    return tuple(groups)


def ready(st, sparse=False, waiting=(), direct=(), special=False):
    """Return one normalized node. Only the current component can have active pairs."""
    if not sparse:
        if st.active or stages.local(st)[0] in ("star", "shared-two"):
            return Node(st)
    if st.active:
        return Node(st, True, waiting, direct, special)
    parts = separate(st.todo) + waiting
    return Node(replace(st, todo=parts[0] if parts else ()), True, parts[1:])


def initial(f):
    return ready(stages.initial(f))


@lru_cache(maxsize=256)
def discount(part):
    j = min(map(len, graph(part).values()))
    return L1 if j <= 1 else L2 if j == 2 else F(1)


def archived(group):
    pairs, links = group
    if len(pairs) == 3:
        return MU**3
    return LINK if links else ALPHA ** len(pairs)


def weight(node):
    """The q^k factor is applied per branch."""
    st = node.st
    val = (
        MU ** len(st.active)
        * ALPHA ** len(st.private)
        * TAU ** len(st.solo)
        * prod(archived(g) for g in st.closed)
    )
    if not node.sparse:
        return val
    val *= prod(discount(c) for c in node.waiting)
    if not st.active:
        return val * (discount(st.todo) if st.todo else 1)
    if not st.todo:
        return val * (ALPHA / MU) ** len(st.active)
    if node.special or len(node.direct) == 2:
        return val * ETA2
    return val * (ETA1 if node.direct else L2)


def sparse_start(node):
    st = node.st
    T = st.todo
    G = graph(T)
    degree = {c: len(row) for c, row in G.items()}
    a = min(T, key=degree.get)

    def advance(remove, active=(), private=(), solo=(), direct=(), special=False):
        new = replace(
            st,
            todo=tuple(c for c in T if c not in remove),
            active=tuple(sorted(active)),
            private=st.private + private,
            solo=st.solo + solo,
        )
        return ready(new, True, node.waiting, direct, special)

    def edge(d, e, *, direct=(), special=False, private=0):
        x = G[d][e]
        pairs = tuple(tuple(z for z in c if z != x) for c in (d, e))
        return (
            (frozenset({x}), advance((d, e))),
            (
                frozenset(),
                advance((d, e), pairs[private:], pairs[:private], direct=direct, special=special),
            ),
        )

    if degree[a] == 0:
        require(len(T) == 1)
        return "isolated", ((frozenset(), advance((a,), solo=(a,))),)
    d = next(iter(G[a]))
    if degree[a] == 1:
        return "end", edge(a, d, private=2 if degree[d] == 1 else 1)
    if degree[a] == 3:
        return "cubic", edge(a, d)
    if max(degree.values()) == 2:
        return "circle", edge(a, d, special=True)

    # A degree-two vertex adjacent to a degree-three one exists by connectivity.
    a, d = next((v, w) for v in T if degree[v] == 2 for w in G[v] if degree[w] == 3)
    for u, v in combinations(G[d], 2):
        if degree[u] == degree[v] == 2 and v in G[u]:
            return "triangle", edge(u, v, special=True)

    e, f = tuple(w for w in G[d] if w != a)
    if f in G[e]:
        if degree[e] == 2:
            e, f = f, e
        require(degree[e] == 3)
        if a in G[e]:
            return "double", edge(d, e, special=True)
        z = next(w for w in G[e] if w not in (d, f))
        return "adjacent", edge(d, e, direct=(G[e][z], G[d][f]))
    z = next(w for w in G[e] if w not in (d, a))
    return "distinct", edge(d, e, direct=(G[d][f], G[e][z]))


def local(node):
    """Return the rule and pairs (new true variables, child node)."""
    st = node.st
    if not node.sparse:
        name, rows = stages.local(st)
        return name, tuple((on, ready(child)) for on, child in rows)
    if not st.active:
        if not st.todo:
            require(not node.waiting)
            return "finish", ()
        return sparse_start(node)
    if node.direct:
        x = node.direct[0]
        c = next(row for row in st.todo if x in row)
        require(len(set(c).intersection(stages.marks(st.active))) == 1)
        st = replace(st, todo=(c,) + tuple(row for row in st.todo if row != c))
    name, rows = stages.local(st)
    require(name in ("one", "close", "parallel"))
    if node.direct:
        require(name == "one" and rows[0][0] == {x})
    result = []
    for j, (on, child) in enumerate(rows):
        seq = node.direct[1:] if j == 0 else ()
        result.append((on, ready(child, True, node.waiting, seq, node.special)))
    return ("planned" if node.direct else "sparse-" + name), tuple(result)


def transition(f, node, rows):
    old = set(node.st.pairs())
    lhs = F()
    result = []
    for on, child in rows:
        current = set(child.st.pairs())
        add = tuple(sorted(current - old))
        require(all(p in current or not on.isdisjoint(p) for p in old))
        g = base.restrict(f + add, on, ())
        lhs += B ** len(on) * weight(child)
        result.append((g, child, on))
    require(lhs <= weight(node), node, rows, lhs, weight(node))
    return result


def finish(f, st, projected):
    """Assign labels after choosing projection masks. The dropped position can be used again."""
    require(not st.active and not st.todo and len(projected) == len(st.solo))
    seen = set(v for p in st.pairs() for v in p)
    for (name, ids), c in zip(projected, st.solo):
        require(
            (name == proj.FULL and ids == c)
            or (name == proj.PAIR and len(ids) == 2 and set(ids) < set(c))
        )
        require(seen.isdisjoint(ids))
        seen.update(ids)
    have = set(f)
    blocks = [("pair", p) for p in st.private]
    for pairs, links in st.closed:
        active = []
        for x, y, z in links:
            if z not in seen and tuple(sorted((x, y, z))) in have:
                active.append((x, y, z))
                seen.add(z)
        name, group = stages.links([], active, stages.marks(pairs), pairs)
        require(name == "terminal")
        blocks.extend(group)
    require(sum(len(ids) for name, ids in tuple(blocks) + projected) == len(seen))
    mates = stages.marks(st.pairs())
    for c in f:
        if len(c) == 3 and c[0] > 0 and c not in st.solo:
            require(seen.issuperset(c) or any(mates.get(x) in c for x in c), f, st, c)
    return tuple(blocks), frozenset(seen)


def supports(formula, k, st, *, packet, q=Q, L=3, r=3, star=None, width=None, stats):
    if L < 1 or (r < 2 if isinstance(r, int) else len(r) != L or min(r) < 2):
        raise ValueError("bad parameters")
    if width is None:
        width = max(1, (max(1, k).bit_length() - 1) // 10)
    total = k + (k + 1) // (L + 1)
    for projected, extra in proj.choices(st.solo, q, width, k - len(st.pairs())):
        stats["outer"] += 1
        stats["mixed"] += sum(name == proj.PAIR for name, _ in projected)
        blocks, J = finish(formula, st, projected)
        reserve = sum(1 if name == proj.PAIR else 2 for name, _ in projected)
        for core, rules in alg.prepare(formula, J, k, L, r, stats, star):
            for yes, no, left in alg.launches(
                blocks, total + extra - reserve, width, packet_rule=packet
            ):
                for a, b, cap in alg.launches(projected, left + reserve, width, packet_rule=proj.packet):
                    stats["launch"] += 1
                    for T in alg.closures(rules, J, yes | a, no | b, cap, k, stats):
                        stats["leaf"] += 1
                        yield core | T


def solve(formula, k, weights, *, terminal=sat_leaf.solve, stats=None, **options):
    def prices(name):
        return weights[name]

    def packet(types):
        return stages.packet(types, prices)

    f = base.clean(formula)
    stats = Counter() if stats is None else stats
    variables = frozenset(abs(x) for c in f for x in c)
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 100 * (len(f) + len(variables) + 5)))
    if () in f or k < 0:
        return None
    start = initial(f)
    first = start.st.todo + sum(start.waiting, ())
    disjoint = len(set().union(*first)) == 3 * len(first)
    q = proj.SMALL_Q if disjoint else Q

    def search(g, node, budget):
        # Waiting components have no endpoint in any existing mark or single triple.
        if node.st.minimum() + len(node.waiting) > budget or () in g:
            return None
        name, rows = local(node)
        stats[name] += 1
        if name != "finish":
            for h, child, on in transition(g, node, rows):
                y = search(h, child, budget - len(on))
                if y is not None:
                    return y | on
            return None
        current = frozenset(abs(x) for c in g for x in c)

        @lru_cache(maxsize=256)
        def last(U):
            stats["sat-call"] += 1
            return terminal(base.restrict(g, (), current - U), budget)

        for U in supports(g, budget, node.st, packet=packet, q=q, stats=stats, **options):
            result = last(U)
            if result is None and U >= current:
                return None
            if result is not None:
                require(result <= U and len(result) <= budget and base.satisfied(g, result))
                return result
        return None

    return search(f, start, min(k, len(variables)))
