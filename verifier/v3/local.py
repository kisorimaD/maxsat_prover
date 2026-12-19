"""Reconstruct local inspections without the C++ worker or search history."""
from dataclasses import replace
from itertools import combinations

from synthesis.language import TRIPLES, fields, integer, require
from verifier.formula import Clause, Formula, input_formula, parse_formula, parse_weight
from verifier.semantic import group_images, transitions
from verifier.v2.fold import fold


def initial(order, rare):
    formula = input_formula([(s,) for s in order])
    if rare == "any":
        return formula
    return replace(formula, clauses=tuple(
        replace(c, tails=() if rare == "unit" else ((c.id, "nonempty"),))
        if c.literals == (-1,) else c for c in formula.clauses))


def outcomes(formula, site, op, degrees):
    """Use combinations, independent of the worker's placement recursion."""
    clauses = formula.clauses
    possible = {c.id for c in clauses if c.tails}
    require(site in possible, "inspection of a closed tail")
    chosen = next(c for c in clauses if c.id == site)
    if chosen.tails[0][1] == "any":
        def update(tails):
            return replace(formula, clauses=tuple(
                replace(c, tails=tails) if c.id == site else c for c in clauses))

        yield "empty", update(())
        if op == "empty-tail":
            yield "nonempty", update(((site, "nonempty"),))
            return
    require(op == "expose-neighbour" and degrees, "invalid or unbounded exposure")
    v = 1 + max(abs(l) for c in clauses for l in c.literals)
    free = sorted(possible - {site})
    for p, n in degrees:
        for i in range(min(p-1, len(free))+1):
            for positive in combinations(free, i):
                rest = sorted(set(free) - set(positive))
                for j in range(min(n, len(rest))+1):
                    for negative in combinations(rest, j):
                        signs = tuple(1 if c.id == site or c.id in positive else
                                      -1 if c.id in negative else 0 for c in clauses)
                        child = [replace(c, literals=tuple(sorted((*c.literals, v*s))),
                                         tails=((c.id, "any"),)) if s else c
                                 for c, s in zip(clauses, signs)]
                        for literal in [v]*(p-1-i)+[-v]*(n-j):
                            cid = len(child)+1
                            child.append(Clause(cid, (literal,), ((cid, "any"),), ("input", cid)))
                        yield (p, n, signs), Formula(len(child)+1, tuple(child))


def choice_key(choice, length):
    if type(choice) is str:
        require(choice in ("empty", "nonempty"), "invalid shape")
        return choice
    fields(choice, ["degrees", "placements"])
    p, n = choice["degrees"]
    require(type(choice["placements"]) is list and len(choice["placements"]) == length,
            "invalid placement dimensions")
    return (integer(p, 1, 29), integer(n, 1, 29),
            tuple(integer(v, -1, 1) for v in choice["placements"]))


def transition_proof(node, formula, actions, depth, parent_m, report):
    kind = node.get("kind")
    report.nodes += 1
    common = ["kind", "formula"]
    require(parse_formula(node["formula"]) == formula, "wrong local snapshot, alias or weight")
    if kind == "call":
        fields(node, common)
        require(len(formula.clauses) < parent_m, "call without progress")
        return [parent_m-len(formula.clauses)]
    rule = {"branch": "assign-both", "minority": "minority",
            "cover": "group-cover", "fold": "fold"}.get(kind)
    if rule:
        require(rule in actions, "action outside the language")
    else:
        require(kind in ("resolve11", "pure"), "unknown transition")
    if kind == "fold":
        require(len(formula.clauses) == parent_m, "fold outside the first local action")
    if kind in ("branch", "minority", "cover", "fold"):
        require(depth > 0, "residual branch limit")
        depth -= 1
    args = {"fold": ["internal", "groups"], "cover": ["variables"]}.get(kind, ["pivot"])
    fields(node, common+args+["alternatives"])
    edges = node["alternatives"]
    require(type(edges) is list and edges, "missing alternatives")
    steps = ([fold(formula, node["internal"], node["groups"])] if kind == "fold"
             else transitions(kind, node, formula))
    require(len(steps) == len(edges), "missing recursive alternative")
    result = []
    for edge, (child, offset) in zip(edges, steps):
        fields(edge, ["offset", "decrease", "proof"] + (["rows", "mask", "images"] if kind == "cover" else []))
        if kind == "cover":
            rows = edge["rows"]
            require(len(rows) < 1 << len(node["variables"]), "identity substitution is not progress")
            mask = sum(1 << r for r in rows)
            images = group_images(node["variables"], rows)
            expected = [images[v] for v in node["variables"]]
            require(type(edge["mask"]) is int and mask == edge["mask"], "incorrect coverage mask")
            actual = edge["images"]
            require(type(actual) is list and expected == actual and
                    all(type(x) is type(y) for x, y in zip(expected, actual)), "incorrect signed substitution")
        drop = len(formula.clauses)-len(child.clauses)
        require(type(edge["decrease"]) is int and edge["decrease"] == drop >= 0, "wrong measure drop")
        require(parse_weight(edge["offset"]) == offset, "wrong reward offset")
        if kind in ("fold", "resolve11", "pure"):
            require(drop > 0, "rewrite without progress")
        result.extend(transition_proof(edge["proof"], child, actions, depth, parent_m, report))
    return result


def replay(node, formula, degrees, left, report, path):
    cfg = report.config
    kind = node.get("kind")
    report.nodes += 1
    if kind == "open":
        return report.open_node(node, path)
    if kind == "strategy":
        fields(node, ["kind", "proof", "drops"])
        drops = transition_proof(node["proof"], formula, cfg["actions"],
                                 cfg["limits"]["branch_depth"]+1, len(formula.clauses), report)
        require(drops == node["drops"] and all(type(x) is int for x in node["drops"]), "incorrect frontier")
        if cfg["measure"] == TRIPLES:
            from .triples import local_price
            cost, info = local_price(report, formula, node["proof"], degrees, drops)
        else:
            cost, info = sum(report.q ** -d for d in drops), {}
        return report.leaf(path, node["proof"]["kind"], cost, drops=drops, **info)
    require(kind == "inspect" and left > 0, "invalid inspection or budget")
    op = node["op"]
    require(op in cfg["inspect"], "forbidden inspection")
    fields(node, ["kind", "op", "children", "clause"] +
           (["closed", "fresh"] if op == "expose-neighbour" else []))
    if op == "expose-neighbour":
        closed = sorted({abs(l) for c in formula.clauses for l in c.literals})
        require(len(closed) < cfg["limits"]["variables"], "variable limit")
        require(node["closed"] == closed and all(type(x) is int for x in node["closed"]) and
                type(node["fresh"]) is int and node["fresh"] == max(closed)+1,
                "false identification of a closed variable")
    site = integer(node["clause"], 1, len(formula.clauses))
    require(type(node["children"]) is list, "expected inspection outcomes")
    report.inspections += 1
    prices = []
    remaining = {}
    for edge in node["children"]:
        fields(edge, ["choice", "child"])
        key = choice_key(edge["choice"], len(formula.clauses))
        require(key not in remaining, "duplicate placement")
        remaining[key] = edge
    # Stream the expected partition. A bad certificate with a large degree
    # range and one missing child must not force exponential allocation.
    for key, child in outcomes(formula, site, op, degrees):
        require(key in remaining, "missing or impossible placement")
        edge = remaining.pop(key)
        prices.append(replay(edge["child"], child, degrees, left-1, report,
                             [*path, [op, site, edge["choice"]]]))
    require(not remaining, "unexpected placement")
    return None if None in prices else max(prices)


def template(node, report):
    d = report.config["domain"]
    return replay(node, initial(d["order"], d["rare"]), d["neighbours"],
                  report.config["limits"]["inspections"], report, ["template"])
