"""Discover support predicates by matching and automatically compose effects."""

from itertools import combinations
from math import ceil

from verifier.vcsp.steps import state_id

from .reduce import apply, reduce


def injection(support):
    """Match labels to distinct containing positions, or return an open premise."""
    owners = {}

    def augment(item, visited):
        for i in sorted(support[item]):
            if i not in visited:
                visited.add(i)
                if i not in owners or augment(owners[i], visited):
                    owners[i] = item
                    return True
        return False

    if not all(augment(x, set()) for x in sorted(support)):
        return None
    positions = {x: i for i, x in owners.items()}
    return [positions[x] for x in sorted(support)]


def find_union(items, arity, limit):
    """An existential query. No size or time cutoff is used for a negative result."""
    eligible = sorted(v for v in items if len(items[v]) <= limit)
    for chosen in combinations(eligible, arity):
        cols = set().union(*(items[v] for v in chosen))
        if len(cols) <= limit:
            return dict(labels=list(chosen), positions=sorted(cols))
    return None


def derive(f, pins, steps, probe, arity=2):
    """Infer a per-join charge, then maximize over unknown retired slots.

    There is no assumption about the name or order of rewrite rules.
    Return an open obligation when no transport can be constructed.
    """
    mode, lo, hi = probe
    fixed = set(map(abs, pins))

    def tokens(row):
        if not (lo <= len(row.args) and (hi is None or len(row.args) <= hi)):
            return set()
        return {abs(x) if mode == "variable" else x for x in row.args}

    incidence = {}
    groups, retired = [], []
    for i, row in enumerate(f.factors):
        for x in tokens(row):
            incidence.setdefault(x, set()).add(i)
        _, child = row.restrict(set(pins))
        if child is None:
            retired.append(i)
        else:
            if any(abs(x) not in fixed for x in tokens(row) - tokens(child)):
                return None, "pin removes a label from a surviving position"
            groups.append([i])
    witness = injection(incidence)
    if witness is None:
        return None, "distinct containing positions unavailable"
    facts = []
    for k in range(1, min(len(incidence), arity) + 1):
        for threshold in range(len(f.factors) + 1):
            if find_union(incidence, k, threshold) is not None:
                if threshold:
                    facts.append([k, threshold - 1])
                break
    state = f.restrict(pins)
    s = len(retired)
    rate = 0
    for move in steps:
        taken = move["take"]
        merged = [pos for i in taken for pos in groups[i]]
        groups = [g for j, g in enumerate(groups) if j not in taken]
        after = apply(state, move)
        if len(move["put"]) > 1:
            return None, "one origin has several destinations"
        if move["put"]:
            lost = set().union(*(tokens(state.factors[i]) for i in taken)) - tokens(after.factors[-1])
            if lost and len(taken) == 1:
                return None, "positive charge without a join"
            if lost:
                rate = max(rate, ceil(len(lost) / (len(taken) - 1)))
            groups.append(sorted(merged))
        else:
            retired.extend(merged)
        state = after
    d = len(f.factors) - len(state.factors)
    missing = {x for x in incidence if abs(x) not in fixed}
    for c in state.factors:
        missing -= tokens(c)
    cases = []
    for e in range(s, d + 1):
        capacity = e
        for k, threshold in facts:
            if threshold >= e:
                capacity = min(capacity, k - 1)
        cases.append([e, capacity, rate * (d - e)])
    effect = dict(
        decrease=d,
        immediate=s,
        retired=sorted(retired),
        origins=groups,
        cases=cases,
        bound=max(a + b for _, a, b in cases),
        missing=sorted(missing),
    )
    return dict(
        state=state_id(f), probe=probe, injection=witness, absence=facts, rate=rate, effect=effect
    ), None


def certificate(f, pins=(), point=None, probes=None, **options):
    point = point or {"m": 2}
    result, steps, history = reduce(f.restrict(pins), point, **options)
    probes = [["variable", 1, None]] if probes is None else probes
    facts, pending = [], []
    for probe in probes:
        fact, reason = derive(f, pins, steps, probe)
        if fact:
            facts.append(fact)
        else:
            pending.append(dict(probe=probe, reason=reason))
    doc = dict(
        format="vcsp-patches-1",
        input=f.data(),
        pins=list(pins),
        point=point,
        steps=steps,
        output=result.data(),
        facts=facts,
        probes=probes,
        open=pending,
        segments=[h["end"] for h in history],
        tables=options.get("tables", 0),
    )
    return doc, dict(history=history, open=pending)
