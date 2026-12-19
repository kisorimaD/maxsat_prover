"""Search for cheaper formulas inside branches, before selecting a cover.

The actions at successive depths describe the whole arm in the coordinates
of the original pattern. Thus a successful path can be exported as a single
transition. No observations of a particular instance enter the search.
"""

from collections import Counter
from itertools import combinations

from verifier.vcsp.local import boundary, check_syntax, project

from .core import assignments, integer, require
from .discover import proposals, raw, render, surface_rank
from .local import reprice
from .pattern import names, validate_action


def comparison_rows(p):
    if p["weights"] == "*" and all(op == "or" for op, _, _ in p["rows"]):
        # For read-once OR groups, turning a set T of tail bits on
        # changes each support H to H \ T, then removes supersets.
        # All-false therefore suffices *in search*. Replay still checks
        # every permitted assignment of every independent bit.
        for ones in assignments(sorted(names(p) - set(p["private"]))):
            yield ones, dict.fromkeys(p["tails"], False)
    else:
        yield from boundary(p)


def edits(state, pins):
    """Do not spend the edit budget on rows already removed by assignment."""
    fixed = tuple(r for r in state if r[0] == "or" and not pins.isdisjoint(r[1]))
    live = tuple(r for r in state if r not in fixed)

    def combine(remaining):
        return tuple(sorted(remaining + fixed, key=lambda x: x[2]))

    # Try the smallest possible heads across all pairs before the full
    # list of one-edit candidates. Only the cost test accepts a join.
    for i, j in combinations(range(len(live)), 2):
        op, _, first = live[i]
        gate, _, second = live[j]
        if gate == op:
            row = (op, (), tuple(sorted(first + second)))
            yield combine(live[:i] + live[i + 1 : j] + live[j + 1 :] + (row,))
    for candidate in proposals(live):
        yield combine(candidate)


def variants(p, start, depth, limit, stats):
    """Yield progressively edited arms and a witness for each one."""
    integer(depth, 0, 12)
    integer(limit, 1)
    require(check_syntax(p, [start]), "invalid starting action")
    require(
        start["keep"] == list(range(len(p["rows"]))) and all(not ids for _, _, ids in start["emit"]),
        "expected a pin with optional tests",
    )
    yield [start]
    if not depth:
        return
    initial = raw(p, start)
    pins = set(start["pin"])
    seen = {initial}
    todo = [(initial, [start])]
    inspected = 0
    table = [(xs, tails, project(p, start, xs, tails)) for xs, tails in comparison_rows(p)]
    for _ in range(depth):
        children = []
        for state, path in todo:
            for candidate in edits(state, pins):
                if candidate in seen or surface_rank(candidate) >= surface_rank(state):
                    continue
                if inspected == limit:
                    stats["truncated"] += 1
                    return
                inspected += 1
                stats["examined"] += 1
                seen.add(candidate)
                trial = render(p, candidate)
                trial["pin"] = start["pin"].copy()
                if not validate_action(p, trial):
                    continue
                if any(project(p, trial, xs, tails) != cost for xs, tails, cost in table):
                    continue
                stats["accepted"] += 1
                route = [*path, trial]
                children.append((candidate, route))
                yield route
        if not children:
            break
        todo = children


def expand(p, options, needs, depth, limit):
    """A cost-preserving descendant covers exactly its ancestor's rows."""
    integer(depth, 0, 12)
    integer(limit, 1)
    stats = Counter(truncated=0, examined=0, accepted=0)
    paths = []
    ancestors = []
    for i, a in enumerate(options):
        for path in variants(p, a, depth, limit, stats):
            ancestors.append(i)
            paths.append(path)
    constraints = [sum(1 << j for j, i in enumerate(ancestors) if mask >> i & 1) for mask in needs]
    return (
        [path[-1] for path in paths],
        paths,
        constraints,
        dict(depth=depth, limit_per_arm=limit, seeds=len(options), **stats),
    )


def refine(rule, q, mark=1, outside=(), *, depth=2, limit=500):
    """Keep the supplied pins and choose the best simple continuation for each."""
    from fractions import Fraction

    from verifier.vcsp.impact import surfaces

    p = rule["pattern"]
    stats = Counter(truncated=0, examined=0, accepted=0)

    def score(path):
        a = path[-1]
        price = Fraction(reprice(p, [a], q, mark, outside)["sum"])
        return price, surfaces(p, a)[2], surface_rank(raw(p, a))

    paths = [min(variants(p, a, depth, limit, stats), key=score) for a in rule["actions"]]
    result = dict(rule, actions=[path[-1] for path in paths])
    report = dict(
        before=reprice(p, rule["actions"], q, mark, outside),
        after=reprice(p, result["actions"], q, mark, outside),
        edits=[len(path) - 1 for path in paths],
        **stats,
    )
    return result, paths, report
