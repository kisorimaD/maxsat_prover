"""Executable primitives for soft OR. No dependency on an earlier dispatcher."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations

from .core import Factor, require
from .embedding import instantiate, restore
from .pairs import canonical
from .pattern import grouped, head_template
from .reduce import apply, lift, patch, project
from .stars import RAY, star


def incidence(f):
    occ = defaultdict(list)
    for i, row in enumerate(f.factors):
        for x in row.args:
            occ[x].append(i)
    return occ


def closed(rows, occ):
    """Produce an assignment satisfying all touched slots, or a full injection.

    A failed augmenting search visits exactly the right-hand neighbours
    of the reached variables. Every such slot has its own reached owner.
    """
    owner = {}
    seen = set()

    def assign(x):
        for i in occ[x] + occ[-x]:
            if i in seen:
                continue
            seen.add(i)
            if i not in owner or assign(owner[i]):
                owner[i] = x
                return True
        return False

    for v in sorted(set(map(abs, occ))):
        seen.clear()
        if not assign(v):
            witness = [owner[i] if owner[i] in rows[i].args else -owner[i] for i in sorted(seen)]
            return patch(seen, set(map(abs, witness)), 0, witness=witness)
    return None


def simplify(f):
    rows = f.factors
    index = {}
    for i, g in enumerate(rows):
        values = set(g.args)
        if not values or any(-x in values for x in values):
            return patch([i], [], 0 if values else g.cost)
        body = tuple(sorted(values))
        if len(values) < len(g.args):
            return patch([i], [], 0, [Factor("or", body, g.cost)])
        if body in index:
            j = index[body]
            return patch([i, j], [], 0, [Factor("or", body, rows[j].cost + g.cost)])
        if len(body) == 1 and (-body[0],) in index:
            j = index[(-body[0],)]
            return next(project(f, (j, i), ()))
        index[body] = i
    occ = incidence(f)
    for x in sorted(set(map(abs, occ))):
        pos, neg = occ[x], occ[-x]
        if not (pos and neg):
            return patch(pos + neg, [x], 0, witness=[x if pos else -x])
        if len(pos) + len(neg) == 2:
            return next(project(f, pos + neg, [x]))
    return closed(rows, occ)


def clean(f, *, audit=False):
    """All active normalizations use delete, contract, or literal deduplication."""
    frames = []
    while f.factors:
        move = simplify(f)
        if not move:
            break
        child = apply(f, move)
        if audit:
            from verifier.vcsp.steps import check_patch

            require(check_patch(f, move) == child, "different local projection")
        frames.append((f, move))
        f = child
    return f, frames


def undo(frames, ones):
    for f, move in reversed(frames):
        ones = lift(f, move, ones)
    return ones


@lru_cache(maxsize=4096)
def pair_key(rows):
    return canonical(rows)


def pair(f, occ, catalog, routes=None):
    limit = 5 if routes is not None else 4
    slots = {x: set(occ[x] + occ[-x]) for x in sorted(f.variables) if len(occ[x]) + len(occ[-x]) <= limit}
    for x, y in combinations(slots, 2):
        if slots[x].isdisjoint(slots[y]):
            continue
        touched = sorted(slots[x] | slots[y])
        if len(touched) > 4 and routes is None:
            continue

        def sign(i, v):
            row = f.factors[i]
            return "+" if v in row.args else "-" if -v in row.args else "0"

        key, order, signs, positions = pair_key(tuple(sign(i, x) + sign(i, y) for i in touched))
        if routes is not None and key not in routes:
            continue
        match = dict(
            roles=[(x, y)[i] * (1 if s == "+" else -1) for i, s in zip(order, signs)],
            positions=[touched[i] for i in positions],
        )
        p = head_template("weighted", key.split(), dirty=False)
        a = grouped(p, catalog["rules"][key])
        return p, a, match
    return None


def classify(f, occ, limit=RAY):
    index = {}
    for v in sorted(f.variables):
        x = v if len(occ[v]) >= len(occ[-v]) else -v
        args = [[len(f.factors[i].args) for i in occ[s]] for s in (x, -x)]
        index.setdefault(star(*args, limit=limit), x)
    return index


def observe(f, occ, x):
    """Classify all partners of x in binary positions with the same sign."""
    four = len(occ[x]) + len(occ[-x]) == 4
    labels = set()
    for i in occ[x]:
        if len(f.factors[i].args) != 2:
            continue
        y = next(v for v in f.factors[i].args if v != x)
        positions = occ[y] + occ[-y]
        if four and len(positions) == 4 and len(occ[y]) == 1:
            labels.add("rare")
        else:
            unit = any(len(f.factors[k].args) == 1 for k in positions)
            if four and len(positions) == 3:
                labels.add("triple_unit" if unit else "triple")
            else:
                labels.add("unit" if unit else "free")
    if "rare" in labels:
        return "rare" if len(labels) == 1 else "mixed"
    return next((tag for tag in ("triple_unit", "triple", "unit") if tag in labels), "free")


def select(f, tree, catalog, projection, *, audit=False):
    occ = incidence(f)
    found = pair(f, occ, catalog, tree.get("routes"))
    if found:
        p, a, m = found
        return "project", [(instantiate(f, p, a, m), lambda xs: restore(f, p, a, m, xs))], None
    if "layer" in tree:
        from .discover import adjacent_layers

        match = next(adjacent_layers(f), None)
        if match:
            _, m = match
            p = tree["layer"]["pattern"]
            (a,) = tree["layer"]["actions"]
            return "layer", [(instantiate(f, p, a, m), lambda xs: restore(f, p, a, m, xs))], None
    for rule in projection if type(projection) is list else [projection]:
        single = project_literal(f, occ, rule)
        if single:
            return single
    if "interfaces" in tree:
        from .interfaces import eliminate

        block = eliminate(f, tree["interfaces"], audit=audit)
        if block:
            return block
    limit = RAY + int("pairs" in tree)
    index = classify(f, occ, limit)
    for stage in tree["phases"]:
        for record in stage["tests"]:
            x = index.get(tuple(record["star"]))
            if x is None:
                continue
            port = None
            if "probe" in record:
                direction = record["probe"]
                if direction == "port":
                    (i,) = occ[-x]
                    port = max(
                        (v for v in f.factors[i].args if v != -x), key=lambda v: len(occ[v]) + len(occ[-v])
                    )
                    result = "port" + str(len(occ[port]) + len(occ[-port]))
                elif not direction:
                    result = observe(f, occ, x) + "/" + observe(f, occ, -x)
                else:
                    result = observe(f, occ, direction * x)
                (branch,) = [a for a in record["alternatives"] if a["result"] == result]
                record = dict(star=record["star"], **branch)
            if "inspect" in record:
                exposed = record["inspect"] * x
                binary = next(f.factors[i].args for i in occ[exposed] if len(f.factors[i].args) == 2)
                lit = next(v for v in binary if v != exposed)
                side = 1 if len(occ[lit]) == 2 else -1
                y = lit * side
                neighbour = list(
                    star(*[[len(f.factors[i].args) for i in occ[z]] for z in (y, -y)], limit=limit)
                )
                flags = [observe(f, occ, -v) == "unit" for v in (exposed, lit)]
                (choice,) = [
                    a
                    for a in record["alternatives"]
                    if a["other"] == neighbour and a["side"] == side and a["marked"] == flags
                ]
                if choice["focus"]:
                    x = y
                record = dict(
                    star=neighbour if choice["focus"] else record["star"],
                    pins=[[1], [-1]],
                    worst=choice["worst"],
                    observed=record["star"],
                    focus=choice["focus"],
                )
            roles = {1: x}
            if len(record["pins"][1]) == 2:
                (side,) = occ[-x]
                roles[2] = port or next(v for v in f.factors[side].args if v != -x)
            branches = []
            for pins in record["pins"]:
                assignment = {roles[abs(i)] * (1 if i > 0 else -1) for i in pins}
                ones = {v for v in assignment if v > 0}
                branches.append((f.restrict(sorted(assignment)), lambda xs, ones=ones: set(xs) | ones))
            return "split", branches, record
    require(all(list(k) in tree["terminal"] for k in index), "unclassified pivot")
    return "terminal", [], None


def bounded_terminal(f, *, audit=False):
    """Variable elimination on induced width <= 2. A table on the remaining
    ports adds at most one neighbour to a vertex that just lost one.
    """
    stack = []
    while f.variables:
        x = min(f.variables)
        incident = [i for i, c in enumerate(f.factors) if x in c.args or -x in c.args]
        ports = {abs(v) for i in incident for v in f.factors[i].args} - {x}
        require(len(ports) <= 2, "induced width violated")
        move = next(project(f, incident, [x], tables=2))
        child = apply(f, move)
        if audit:
            from verifier.vcsp.steps import check_patch

            require(check_patch(f, move, tables=2) == child, "terminal mismatch")
        stack.append((f, move))
        f = child
    return f.value(set()), undo(stack, set())


def project_literal(f, occ, rule):
    """Match the two signed roles of the synthesized simplification."""
    if rule is None:
        return None
    pattern = rule["pattern"]
    (change,) = rule["actions"]
    counts = [sum(t in body for _, body, _ in pattern["rows"]) for t in (1, -1)]
    for v in sorted(f.variables):
        x = v if len(occ[v]) >= len(occ[-v]) else -v
        if [len(occ[x]), len(occ[-x])] != counts:
            continue
        positions = occ[x] + occ[-x]
        common = set.intersection(*(set(f.factors[i].args) for i in positions))
        if common:
            other = min(common)
            match = dict(roles=[x, other], positions=positions)
            return (
                "remove",
                [(instantiate(f, pattern, change, match), lambda xs: restore(f, pattern, change, match, xs))],
                None,
            )
    return None
