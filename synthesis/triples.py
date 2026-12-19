"""Polynomial reductions for the optional degree-three potential.

Clause positions, including repeated clauses, are distinct vertices. The
matching here only injects degree-three variables into positions. It does
not call a graph optimizer or require a weighted matching theorem.
"""
from collections import Counter, deque

from .language import require


def count(rows):
    return sum(d == 3 for d in Counter(abs(l) for c, _ in rows for l in c).values())


def guarded(rows, occ, variables):
    """Find a redundant literal of degree >=4 covering every occurrence of y."""
    for y in variables:
        sites = occ[y]+occ[-y]
        i = sites[0]
        for x in rows[i][0]:
            if abs(x) != y and len(occ[x])+len(occ[-x]) >= 4 and all(x in rows[j][0] for j in sites):
                return x, y, i


def inject(triples):
    """Augment one left vertex at a time, or return a closed satisfiable set.

    On failure all reached slots are matched to different reached variables.
    All remaining occurrences of those variables are in the reached slots.
    """
    owners, used = {}, {}
    for start in triples:
        todo, parent = deque([start]), {}
        while todo:
            x = todo.popleft()
            for i in triples[x]:
                if i in parent:
                    continue
                parent[i] = x
                if i in owners:
                    todo.append(owners[i])
                    continue
                # Flip the alternating path ending at this free slot.
                while i is not None:
                    x = parent[i]
                    owners[i] = x
                    i, used[x] = used.get(x), i
                break
            else:
                continue
            break
        else:
            return False, {i: owners[i] for i in parent}
    return True, owners


def tight(triples, owners):
    """Matched variables without an alternating path to a free position.

    Start at every free position and traverse the directed matching graph
    in reverse. The remaining variables and their matched positions form
    a closed satisfied block, even when the injection itself was complete.
    """
    back = {v: [] for v in triples}
    live = set()
    for v, sites in triples.items():
        for i in sites:
            if i in owners:
                back[owners[i]].append(v)
            else:
                live.add(v)
    todo = list(live)
    while todo:
        for v in back[todo.pop()]:
            if v not in live:
                live.add(v)
                todo.append(v)
    return {i: x for i, x in owners.items() if x not in live}


def double(triples):
    """Cover two slots by one majority literal, all others by a matching.

    Each entry is ordered with the two same-sign slots first. If a
    minimum set S touches |S|+1 slots then every v in S works. See the
    counting argument in search/TRIPLES.md.
    """
    for v, (i, j, opposite) in triples.items():
        others = {x: [t for t in sites if t != i and t != j]
                  for x, sites in triples.items() if x != v}
        ok, owners = inject(others)
        if ok and opposite in owners:
            closed = tight(others, owners)
            if opposite in closed:
                return v, closed


def reduce(rows, occ, variables, undo, log):
    """Return one strictly shortening reduction, or None at a fixed point."""
    guard = guarded(rows, occ, variables)
    if guard:
        x, y, i = guard
        clause, w = rows[i]
        if log:
            log("guard", literal=x, covered=y, clause=i)
        return 0, rows[:i]+((tuple(v for v in clause if v != x), w),)+rows[i+1:]
    triples = {x: occ[x]+occ[-x] if len(occ[x]) == 2 else occ[-x]+occ[x]
               for x in variables if len(occ[x])+len(occ[-x]) == 3}
    ok, owners = inject(triples)
    pivot = None
    if ok:
        closed = tight(triples, owners)
        if not closed:
            extra = double(triples)
            if extra is None:
                if log:
                    log("injection", slots=sorted(owners.items()))
                return None
            pivot, closed = extra
        owners = closed
    require(owners and len(set(owners.values())) == len(owners), "non-injective matching")
    chosen = dict(owners)
    if pivot is not None:
        i, j, _ = triples[pivot]
        chosen[i] = chosen[j] = pivot
    truths = {x if i in occ[x] else -x for i, x in chosen.items()}
    require(len(truths) == len(set(chosen.values())), "conflicting autarky")
    for i, x in chosen.items():
        require(i in triples[x] and all(j in chosen for j in triples[x]), "open autarky")
    undo.extend((x, None) for x in sorted(truths))
    reward = sum(rows[i][1] for i in chosen)
    if log:
        log("autarky", clauses=list(chosen), truths=sorted(truths), offset=reward,
            tight=ok and pivot is None, majority=pivot)
    return reward, tuple(pair for i, pair in enumerate(rows) if i not in chosen)
