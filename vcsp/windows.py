"""An existential neighbourhood query, independent of named rules.

Choose some roles, take every position at those roles and bound the
remaining boundary either by the number of names or by the number of
positions carrying external literals. Both are useful even when there
is no bound on clause length.
"""

from .core import INF, rational, require
from .measure import delta, rank, ratio
from .pattern import validate_window as validate
from .reduce import apply, project


def window(roles, slots, ports=None, dirty=None):
    spec = dict(roles=list(roles), slots=list(slots), ports=ports, dirty=dirty)
    validate(spec)
    return spec


def examples(f, spec):
    """Enumerate all matches, propagating violated boundary constraints.

    With t dirty positions allowed, at least one of any t+1 currently
    dirty positions must become internal. Similarly at least one of
    p+1 distinct outside names must be added to meet a bound of p.
    Branch on these choices first. A block can be reached in multiple
    orders, so a failed path only closes its exact set of roles.
    """
    validate(spec)
    labels = [set(map(abs, c.args)) for c in f.factors]
    incident = {}
    for i, slot in enumerate(labels):
        for v in slot:
            incident.setdefault(v, set()).add(i)
    lo, hi = spec["slots"]
    a, b = spec["roles"]
    eligible = {v for v, slots in incident.items() if len(slots) <= hi}
    seen = set()
    dirty, ports = spec["dirty"], spec["ports"]

    def visit(inner, slots):
        if inner in seen:
            return
        seen.add(inner)
        if dirty is not None or ports is not None:
            missing = [labels[i] - inner for i in sorted(slots) if not labels[i] <= inner]
        else:
            missing = []
        if dirty is not None and len(missing) > dirty:
            choices = missing[: dirty + 1]
        elif ports is not None and len(outside := set().union(*missing)) > ports:
            choices = ({v} for v in sorted(outside)[: ports + 1])
        else:
            if len(inner) >= a and len(slots) >= lo:
                yield dict(private=sorted(inner), take=sorted(slots))
            choices = ({v} for v in sorted(eligible - inner))
        if len(inner) >= b:
            return
        for add in choices:
            if len(add) + len(inner) > b or not add <= eligible:
                continue
            larger = inner | add
            if larger in seen:
                continue
            more = slots.union(*(incident[v] for v in add))
            if len(more) <= hi:
                yield from visit(larger, more)

    yield from visit(frozenset(), set())


def alternatives(f, witness):
    """Search the common single-gate and synthesized two-tail grammars."""
    vs, take = witness["private"], witness["take"]
    if len(take) <= 13:
        yield from project(f, take, vs)
    if f.profile != "weighted" or not 2 <= len(take) <= 9:
        return
    if any(f.factors[i].op != "or" or f.factors[i].cost == INF for i in take):
        return
    dirty = sum(any(abs(v) not in vs for v in f.factors[i].args) for i in take)
    if dirty == 2:
        from .interfaces import synthesize, tail_projection

        yield tail_projection(f, synthesize(), vs, take)


def certificate(f, spec, point=None):
    """A positive or negative observation, optionally with a cheaper patch.

    This selects a single occurrence. Failure of its projection is not
    a negative existential fact about other occurrences.
    """
    point = point or {"m": 2}
    require(type(point) is dict and all(rational(x) > 0 for x in point.values()), "invalid price")
    hit = next(examples(f, spec), None)
    result = dict(
        format="vcsp-window-1",
        input=f.data(),
        query=dict(window=spec, exists=hit is not None),
        witness=hit,
        patch=None,
        output=f.data(),
        point=point,
        price="1",
    )
    if hit:
        for step in alternatives(f, hit):
            out = apply(f, step)
            cost = ratio(delta(f, out, point), point)
            if rank(out) < rank(f) and cost < rational(result["price"]):
                result.update(patch=step, output=out.data(), price=str(cost))
    return result


def parse_constraints(tests):
    """Public format also used by interactive guards and by the solver."""
    from .core import fields
    from .pattern import window_key

    require(type(tests) is list, "expected a list of window tests")
    for test in tests:
        fields(test, "window", "exists")
        require(test["exists"] is False, "a refusal supplies a negative condition")
    return tuple(window_key(test["window"]) for test in tests)


def tests_for(specs):
    return [dict(window=window((a, b), (m, n), p, q), exists=False) for a, b, m, n, p, q in specs]
