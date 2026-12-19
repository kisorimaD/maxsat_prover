"""Lift concrete incidences to open configurations, then simplify their surface.

Every intermediate right hand side is checked against the *same* original
boundary. All positions, including a removed one, still have a meaning.
There is no axiom associated with any particular sequence of moves.
"""

from collections import Counter
from itertools import combinations

from verifier.vcsp.local import analyze
from verifier.vcsp.steps import canonical

from .core import INF, integer, require
from .embedding import inspect, instantiate
from .library import bundle, entry
from .measure import rank
from .pairs import synthesize as quotient
from .pattern import RULE, action, grouped, names, template


def extract(f, private, ports=(), *, fixed=False):
    """Generalize an occurrence-closed set into independent typed tails.

    Keep exactly the supplied roles. Each other literal becomes part of
    its position's tail. The input assignment is not used as evidence.
    """
    exposed = list(private) + list(ports)
    require(
        private and len(set(exposed)) == len(exposed) and set(exposed) <= f.variables,
        "supply distinct existing positive names and at least one private name",
    )
    require(all(integer(x, 1) for x in exposed), "bad name")
    positions = [i for i, c in enumerate(f.factors) if not set(private).isdisjoint(map(abs, c.args))]
    role = {x: j for j, x in enumerate(exposed, 1)}
    rows, widths, costs = [], {}, []
    for i, pos in enumerate(positions):
        c = f.factors[pos]
        require(c.op != "table", "a dense table has no opaque tail")
        head = [role[abs(x)] * (1 if x > 0 else -1) for x in c.args if abs(x) in role]
        tag = "t" + str(i)
        widths[tag] = [0, 3 - len(head) if f.profile == "minones" else None]
        rows.append([c.op, head, tag])
        if f.profile != "minones" and fixed:
            require(c.cost != INF and c.cost.denominator == 1, "expected integral soft inputs")
            costs.append(int(c.cost))
    p = template(f.profile, rows, range(1, len(private) + 1), widths=widths, weights=costs or None)
    require(len(names(p)) == len(exposed), "port outside the chosen configuration")
    m = dict(roles=exposed, positions=positions)
    inspect(f, p, m)
    return p, m


def raw(p, a):
    """View an action as gates with lists of source positions."""
    rows = [(p["rows"][i][0], tuple(p["rows"][i][1]), (i,)) for i in a["keep"]]
    rows.extend((op, tuple(h), tuple(g)) for op, h, g in a["emit"])
    return tuple(sorted(rows, key=lambda x: x[2]))


def render(p, rows):
    keep, emit = [], []
    for op, head, group in rows:
        if len(group) == 1 and p["rows"][group[0]][:2] == [op, list(head)]:
            keep.append(group[0])
        else:
            emit.append([op, list(head), list(group)])
    return action(p, keep=keep, emit=emit)


def surface_rank(rows):
    return len(rows), sum(len(h) for _, h, _ in rows), sum(len(g) for _, _, g in rows)


def proposals(rows):
    """One deletion, head shortening or contraction with read-once prices."""
    for i, (op, head, group) in enumerate(rows):
        rest = rows[:i] + rows[i + 1 :]
        yield rest
        for j in range(len(head)):
            shorter = head[:j] + head[j + 1 :]
            yield rows[:i] + ((op, shorter, group),) + rows[i + 1 :]
        for j in range(i + 1, len(rows)):
            gate, other, positions = rows[j]
            if gate != op:
                continue
            pool = tuple(dict.fromkeys(head + other))
            # The truth check decides which names can be forgotten when
            # two heads are combined. No operation on tails is assumed
            # beyond disjoint grouping under the same operator.
            for k in range(len(pool) + 1):
                for args in combinations(pool, k):
                    if any(-x in args for x in args):
                        continue
                    join = op, args, tuple(sorted(group + positions))
                    yield rows[:i] + (join,) + rows[i + 1 : j] + rows[j + 1 :]


def selector(p):
    if (
        p["private"] != [1, 2]
        or names(p) != {1, 2}
        or not all(op == "or" and args for op, args, _ in p["rows"])
    ):
        return None
    heads = [
        "".join("+" if v in args else "-" if -v in args else "0" for v in (1, 2)) for _, args, _ in p["rows"]
    ]
    candidate = quotient(heads, optional=True)
    if candidate and candidate["minimum"] < len(heads):
        return grouped(p, candidate)
    return None


def simplify(pattern, *, depth=2, limit=500, selectors=True):
    """Breadth-first synthesis of a smaller equivalent open formula.

    'path' is a sequence of complete alternatives relative to the original
    pattern. The best accepted surface can be installed as one local rule.
    """
    integer(depth, 1, 12)
    integer(limit, 1)
    first = raw(pattern, action(pattern))
    seen = {first}
    level = [(first, [])]
    best, derivation = surface_rank(first), []
    tried, accepted, stopped = 0, 0, False
    counterexample = None

    def edits(state):
        if selectors and state == first:
            found = selector(pattern)
            if found:
                yield raw(pattern, found)
        yield from proposals(state)

    for _ in range(depth):
        children = []
        for state, path in level:
            for candidate in edits(state):
                if candidate in seen or surface_rank(candidate) >= surface_rank(state):
                    continue
                if tried >= limit:
                    stopped = True
                    break
                seen.add(candidate)
                trial = render(pattern, candidate)
                tried += 1
                check = analyze(pattern, [trial])
                if not check["admissible"] or not check["equivalent"]:
                    if counterexample is None and not check["equivalent"]:
                        counterexample = dict(proposal=trial, boundary=check["witness"])
                    continue
                accepted += 1
                steps = path + [trial]
                if surface_rank(candidate) < best:
                    best, derivation = surface_rank(candidate), steps
                children.append((candidate, steps))
            if stopped:
                break
        if not children or stopped:
            break
        level = children
    report = dict(
        examined=tried,
        accepted=accepted,
        truncated=stopped,
        depth=depth,
        before=list(surface_rank(first)),
        after=list(best),
        rejection=counterexample,
    )
    if derivation:
        report.update(rule=dict(format=RULE, pattern=pattern, actions=[derivation[-1]]), path=derivation)
    return report


def anchors(formula, max_private, slots):
    """Yield small full neighbourhoods, first closed, then with one port."""
    source = formula.factors
    occ = {
        v: {i for i, c in enumerate(source) if v in c.args or -v in c.args} for v in sorted(formula.variables)
    }
    repeated = {
        i: {x for x, count in Counter(map(abs, c.args)).items() if count > 1} for i, c in enumerate(source)
    }
    for size in range(1, max_private + 1):
        for private in combinations(occ, size):
            touched = set().union(*(occ[x] for x in private))
            if len(touched) > slots:
                continue
            blocked = set().union(*(repeated[i] for i in touched))
            if not blocked.isdisjoint(private):
                continue  # explicit heads require normalized variables
            if len(private) > 1 and not set.intersection(*(occ[x] for x in private)):
                continue
            yield private, ()
            public = {abs(x) for i in touched for x in source[i].args} - set(private)
            for x in sorted(public - blocked):
                yield private, (x,)


def layer_pattern(profile, op="or"):
    """Two public heads over the same opaque tail, at their common cost."""
    return template(
        profile, [[op, [s], "shared"] for s in (1, -1)], [], widths={"shared": [0, None]}, weights="layer"
    )


def adjacent_layers(formula):
    """Index all single-literal exposures by their remaining arguments."""
    seen = {}
    for i, gate in enumerate(formula.factors):
        if gate.op == "table" or gate.cost == INF:
            continue
        args = sorted(gate.args)
        if len(set(map(abs, args))) < len(args):
            continue
        for j, x in enumerate(args):
            tail = tuple(args[:j] + args[j + 1 :])
            reverse = gate.op, -x, tail
            if reverse in seen:
                yield gate.op, dict(roles=[-x], positions=[seen[reverse], i])
            seen[gate.op, x, tail] = i


def discover(formula, *, private=(), ports=(), slots=6, max_private=2, fixed=False, depth=2, limit=500):
    """Produce a library and the witnesses that motivated its entries."""
    integer(max_private, 1, 2)
    integer(slots, 1, 10)
    integer(limit, 1)
    require(private or not ports, "explicit ports require a private set")

    def candidates():
        if private:
            yield extract(formula, private, ports, fixed=fixed)
            return
        if not fixed and slots >= 2 and formula.profile != "minones":
            for op, match in adjacent_layers(formula):
                yield layer_pattern(formula.profile, op), match
        for inner, exposed in anchors(formula, max_private, slots):
            yield extract(formula, inner, exposed, fixed=fixed)

    seen, entries, examples = set(), [], []
    examined, truncated = 0, False
    for p, m in candidates():
        if examined >= limit:
            truncated = True
            break
        require(len(p["rows"]) <= slots, "increase the slot limit to cover this neighbourhood")
        key = canonical(p)
        if key in seen:
            continue
        seen.add(key)
        info = simplify(p, depth=depth, limit=limit - examined)
        examined += info["examined"]
        truncated |= info["truncated"]
        rule = info.pop("rule", None)
        example = dict(match=m, **info)
        if rule is not None:
            out = instantiate(formula, p, rule["actions"][0], m)
            require(rank(out) < rank(formula), "symbolic step did not progress")
            name = "auto-" + str(len(entries) + 1)
            entries.append(entry(name, rule, origin="synthesized", derivation=info.pop("path")))
            example.update(id=name)
        examples.append(example)
    reason = "budget exhausted" if truncated else "no improvement in the enumerated grammar"
    pending = [] if entries else [dict(reason=reason)]
    return bundle(entries, pending), dict(examined=examined, truncated=truncated, examples=examples)
