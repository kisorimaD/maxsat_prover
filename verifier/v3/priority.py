"""Replay the Priority baseline plus guarded local extensions.

No constraints or rows from the optimizer are trusted here. A dynamic
extension is admissible only with the language's mandatory incidence,
rank and joint-mass guard. Recorded input traces witness concrete effects,
not the exhaustiveness of that guard's positive domain.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod

from synthesis.language import CONTACT, SHORT_MEASURE, digest, encode, fields, integer, require, tests
from verifier.formula import Clause, Formula
from verifier.semantic import check_cover, group_images, substitute
from verifier.v2 import PRIORITY_PROFILE, verify
from verifier.v2.fold import check_groups, fold
from verifier.v2.weighted_state import replay as replay_cleanup, snapshot
from .decision import compare


def contacts(node):
    # Derive the prerequisites from the *verified* dispatcher path. Any
    # future reordering that drops one of these exclusions must be reproved.
    graph = {r[0]: r for r in node["control"][0]["policy"]["nodes"]}
    current = "root"
    negative = []
    while current != "mixed-singleton":
        row = graph[current]
        negative.append(row[2])
        current = row[5]
        require(len(negative) <= len(graph), "contact path cycle")
    require({"m<=6", "components>1", "union<=4", "degree>=6", "degree=5",
             "degree=4&rare-nonunit", "no-fours", "no-threes", "signs=2,2&touch-three",
             "signs=2,2&binary-singleton"} <= set(negative), "contact lemma lacks an exclusion")
    order = node["order"]
    require(type(order) is list and sorted(order) == [1, 2] and all(type(x) is int for x in order),
            "unknown contact order")
    rows = []
    for present in ([1], [2], [1, 2]):
        selected = min(present, key=order.index)
        others = []
        if selected == 2:
            # At exact (5,1) two shortened units on the same variable
            # contradict the right drop. Hence a third literal survives
            # in a shared clause. The processed triple loses all positions.
            for degree in (3, 4):
                for shared in (1, 2, 3):
                    if degree-shared >= 3:
                        require(degree == 4, "third variable need not be a singleton")
                        others.append([degree, shared])
        possible = not others or bool(set(present) & {k for _, k in others})
        require(not possible or 3-selected == 2, "unproved exact (5,1) contact implication")
        rows.append(dict(present=present, selected=selected, exact_51=possible, other_contacts=others,
                         remaining=3-selected, valid=True))
    require(encode(node["implications"]) == encode(rows), "incorrect contact witnesses")
    return negative


def features(rows, dimension=6):
    counts = Counter(x for c, _ in rows for x in c)
    deg = {abs(x): counts[x]+counts[-x] for x in counts}
    threes = list(deg.values()).count(3)
    fours = list(deg.values()).count(4)
    units = sum(1 for c, _ in rows if len(c) == 1 and
                (deg[abs(c[0])] == 3 or (deg[abs(c[0])] == 4 and counts[c[0]] > 1)))
    if any(v > 4 for v in deg.values()):
        result = [len(rows), 0, 2*threes+fours, 0, 0, units]
    else:
        result = [len(rows), threes, fours, int(threes > 0), units, 0]
    if dimension >= 7:
        result.append(len(rows)-sum(len(c) >= 3 for c, _ in rows))
    if dimension == 8:
        units5 = {c[0] for c, _ in rows if len(c) == 1 and deg[abs(c[0])] == 5 and counts[c[0]] >= 2}
        result.append(0 if any(n > 5 for n in deg.values()) else min(2, len(units5)))
    return result


def cleanup(rows, trace):
    fields(trace, ["formula", "features", "trace", "penalty", "injection"])
    replay_cleanup(rows, trace)
    residual = list(snapshot(trace["formula"]).values())
    require(encode(features(residual)) == encode(trace["features"]), "incorrect regime or unit count")
    return trace["penalty"], residual


def test_on(rows, question):
    scope, name, op, d = question
    if scope == "formula":
        return compare(len(rows), op, d)
    for x in {abs(x) for c, _ in rows for x in c}:
        pos = [len(c) for c, _ in rows if x in c]
        neg = [len(c) for c, _ in rows if -x in c]
        p, n = len(pos), len(neg)
        values = {"degree": p+n, "positive": p, "negative": n, "majority": max(p, n),
                  "minority": min(p, n), "rare-length": pos[0] if p == 1 else neg[0] if n == 1 else 0,
                  "binary-contacts": (pos+neg).count(2)}
        if compare(values[name], op, d):
            return True
    return False


def program(node, cfg, depth, observations):
    limits = cfg["limits"]
    op = node["op"]
    require(("assign-both" if op == "neighbour" else op) in cfg["actions"], "unavailable action")
    require(node["by"] in cfg["select"], "unavailable priority selector")
    integer(node["index"], 0, limits["centres"]-1)
    args = ["by", "index", "op"]
    if op == "unit-dominance":
        args += ["sign"]
        require(integer(node["sign"], -1, 1) != 0, "missing unit sign")
    elif op == "table":
        args += ["boundary"]
        require(observations and "boundary" in cfg["inspect"], "boundary inspection unavailable")
        integer(node["boundary"], 0, limits["boundary"])
        observations -= 1
    elif op != "assign-both":
        args += ["site", "other"]
        require(observations and "expose-neighbour" in cfg["inspect"] and limits["variables"] >= 2,
                "unavailable priority observation")
        observations -= 1
        for k in ("site", "other"):
            require(type(node[k]) is int and node[k] >= 0, "negative occurrence site")
    if op == "group-cover":
        args += ["groups"]
        require(type(node["groups"]) is list and node["groups"], "empty products")
        for group in node["groups"]:
            require(type(group) is list and group and len(set(group)) == len(group) and
                    all(type(x) is int and 0 <= x < 4 for x in group), "invalid product row")
            group_images([1, 2], group)
    elif op == "fold":
        args += ["groups", "matrix"]
        heads = {}
        for j, row in enumerate(node["matrix"], 1):
            require(len(row) == 2 and all(type(s) is int and -1 <= s <= 1 for s in row) and any(row),
                    "invalid fold pattern")
            heads[j] = [i*s for i, s in enumerate(row, 1) if s]
        require(any(len(h) == 2 for h in heads.values()) and len(node["groups"]) < len(heads),
                "fold does not shorten adjacent block")
        for v in (1, 2):
            signs = [x for h in heads.values() for x in h if abs(x) == v]
            require(3 <= len(signs) <= 5 and -v in signs and v in signs, "fold degree outside profile")
        check_groups(heads, [1, 2], node["groups"], {1, 2})
        require(all(abs(s) in (5, 6) for g in node["groups"] for s in g["head"]), "nonfresh selector")
    if "then" in node:
        require(depth > 0, "branch depth exceeded")
        args += ["then"]
        program(node["then"], cfg, depth-1, observations)
    fields(node, args)


def rules(tree, cfg, left):
    if tree["kind"] == "fallback":
        fields(tree, ["kind"])
    elif tree["kind"] == "test":
        fields(tree, ["kind", "test", "yes", "no"])
        require(left and tuple(tree["test"]) in tests(cfg) and type(tree["test"][3]) is int,
                "invalid classifier predicate")
        for side in ("yes", "no"):
            rules(tree[side], cfg, left-1)
    else:
        require(tree["kind"] == "try", "unregistered priority extension")
        fields(tree, ["kind", "program"])
        program(tree["program"], cfg, cfg["limits"]["branch_depth"], cfg["limits"]["inspections"])


def table_transition(rows, x, bound):
    """Rebuild the table from valuations, then verify every encoded penalty."""
    local = [(c, w) for c, w in rows if x in c or -x in c]
    others = [(c, w) for c, w in rows if x not in c and -x not in c]
    boundary = sorted({abs(lit) for c, _ in local for lit in c if abs(lit) != abs(x)})
    n = len(boundary)
    require(n <= bound, "table exceeds its declared boundary")
    losses = {}
    prefixes = {}
    for mask in range(1 << n):
        truth = tuple(v if mask & (1 << (n-j-1)) else -v for j, v in enumerate(boundary))
        value = min(sum(w for c, w in local if set(c).isdisjoint((*truth, lit))) for lit in (x, -x))
        losses[truth] = value
        for i in range(n+1):
            prefixes.setdefault(truth[:i], set()).add(value)
    constant = min(losses.values())
    clauses = {}
    for truth, loss in losses.items():
        if loss > constant:
            length = next(i for i in range(n+1) if len(prefixes[truth[:i]]) == 1)
            clauses[tuple(-v for v in truth[:length])] = loss-constant
    for truth, loss in losses.items():
        require(constant+sum(w for c, w in clauses.items() if set(truth).isdisjoint(c)) == loss,
                "incorrect table encoding")
    return constant, others+list(clauses.items())


def transitions(rows, node):
    """Derive exact reward transitions then convert them to penalties."""
    counts = Counter(x for c, _ in rows for x in c)
    variables = sorted({abs(x) for x in counts})
    if node["by"] == "max-degree":
        variables.sort(key=lambda v: -counts[v]-counts[-v])
    x = variables[node["index"]]
    if counts[x] < counts[-x]:
        x = -x
    formula = Formula(len(rows)+1, tuple(Clause(i, c, (), w) for i, (c, w) in enumerate(rows, 1)))
    op = node["op"]
    names, groups = [x], [[1], [0]]
    if op == "table":
        yield table_transition(rows, x, node["boundary"])
        return
    if op == "unit-dominance":
        truth = node["sign"]*x
        require(sum(w for c, w in rows if c == (truth,)) >= sum(w for c, w in rows if -truth in c),
                "insufficient weight for forced unit")
        steps = [substitute(formula, {abs(truth): truth > 0})]
    elif op != "assign-both":
        c = [c for c, _ in rows if x in c or -x in c][node["site"]]
        y = [v for v in c if abs(v) != abs(x)][node["other"]]
        if op == "neighbour":
            names = [y]
        elif op == "minority":
            rare = [c for c, _ in rows if -x in c]
            require(len(rare) == 1 and y in rare[0], "invalid minority restriction")
            names, groups = [x, y], [[1, 3], [0]]
        elif op == "group-cover":
            names, groups = [x, y], node["groups"]
        else:
            ids = [i for i, (c, _) in enumerate(rows, 1) if x in c or -x in c or y in c or -y in c]
            matrix = [[int(v in rows[i-1][0])-int(-v in rows[i-1][0]) for v in (x, y)] for i in ids]
            require(node["matrix"] == matrix, "fold pattern mismatch")
            fresh = max(variables)
            parts = [dict(head=[(fresh+abs(s)-4)*(1 if s > 0 else -1) for s in g["head"]],
                          ids=[ids[t-1] for t in g["ids"]]) for g in node["groups"]]
            steps = [fold(formula, [abs(x), abs(y)], parts)]
    if op not in ("fold", "unit-dominance"):
        ids = list(map(abs, names))
        flipped = sum(1 << j for j, v in enumerate(names) if v < 0)
        images = [[r ^ flipped for r in g] for g in groups]
        check_cover(formula, ids, {r for group in images for r in group})
        steps = [substitute(formula, group_images(ids, group)) for group in images]
    for child, gain in steps:
        raw = [(c.literals, c.weight) for c in child.clauses]
        lost = sum(w for _, w in rows)-sum(w for _, w in raw)-gain
        require(lost >= 0, "negative penalty")
        yield lost, raw


def calls(rows, node, edges):
    steps = list(transitions(rows, node))
    require(len(steps) == len(edges), "missing recursive call")
    for (lost, raw), edge in zip(steps, edges):
        fields(edge, ["cleanup", "offset", "continuation"])
        require(type(edge["offset"]) is int and edge["offset"] == lost, "wrong penalty offset")
        paid, child = cleanup(raw, edge["cleanup"])
        require(len(child) < len(rows), "nondecreasing priority call")
        if "then" in node:
            for delta, g in calls(child, node["then"], edge["continuation"]):
                yield lost+paid+delta, g
        else:
            require(edge["continuation"] is None, "unexpected continuation")
            yield lost+paid, child


# These identify the three public input files, not paths, effects or answers.
INPUTS = {
    "five-0": "264c4296ce729c6f4252b520c424257b1acf5a9f66dd5f6174663f2b5f20395e",
    "mixed-g5": "2e467c972a4766a2f40b9ee27aa9b5bc37238ea2594e953b101cba9f8798780d",
    "cubic-4-3": "df897db2ea81eb463b28a91c186f2743bd51628f8398eb4b8f9334bfad1fc6a4",
}


def ring(block, length):
    for i in range(length):
        for clause, _ in block:
            body = []
            for x in clause:
                copy = (i+1) % length if clause == [2, 10] and x == 10 else i
                variable = i+1 if abs(x) == 1 else length+10*copy+abs(x)-1
                body.append(variable if x > 0 else -variable)
            yield body, 1


def control_choice(rows, order):
    """Derive the three compared baseline branches from concrete incidence.

    An arbitrary split can have the same six changes as a supporting row.
    The comparisons also require the actual pivot chosen after all prior
    exclusions, including at the second step of a ring.
    """
    variables = sorted({abs(l) for c, _ in rows for l in c})
    incidence = {l: {j for j, (c, _) in enumerate(rows) if l in c}
                 for v in variables for l in (v, -v)}
    slots = {v: incidence[v] | incidence[-v] for v in variables}
    signs = [v if len(incidence[v]) >= len(incidence[-v]) else -v for v in variables]
    units = {c[0] for c, _ in rows if len(c) == 1}
    free = set(variables) - set(map(abs, units))
    require(len(rows) > 6, "comparison belongs to tiny terminal")
    component = {0}
    for _ in variables:
        old = len(component)
        for ids in slots.values():
            if not component.isdisjoint(ids):
                component.update(ids)
        if len(component) == old:
            break
    require(len(component) == len(rows), "comparison lies in different components")
    require(all(len(a | b) > 4 for a, b in combinations(slots.values(), 2)), "earlier pair reduction")
    require(max(map(len, slots.values())) <= 5, "earlier large-degree branch")
    fives = [l for l in signs if len(slots[abs(l)]) == 5]
    if fives:
        x = min(fives, key=lambda l: len(incidence[-l]) == 1 and -l in units)
        require(len(incidence[-x]) == 1 and -x in units and
                not any(s <= incidence[x] for s in slots.values()), "earlier degree-five rule")
        return "five-singleton", x
    fours = [l for l in signs if len(slots[abs(l)]) == 4]
    triples = {v for v in variables if len(slots[v]) == 3}
    require(triples and all(len(incidence[-l]) != 1 or -l in units for l in fours),
            "earlier nonunit four or regular case")
    if not fours:
        eligible = [l for l in signs if -l not in units]
        require(eligible, "cubic cover terminal")
        x = min(eligible, key=lambda l: abs(l) not in free)
        j, = incidence[-x]
        other = next((v for v in rows[j][0] if v != -x), None)
        require(other is not None, "missing rare neighbour")
        if abs(other) in free and len(incidence[other]) == 2:
            x = other
        return "cubic-branch", x
    balanced = {abs(l) for l in fours if len(incidence[l]) == 2}
    singles = [l for l in fours if abs(l) not in balanced]
    require(all(slots[x].isdisjoint(slots[y]) for x in balanced for y in triples),
            "earlier balanced triple contact")
    require(not any(len(rows[i][0]) == 2 for x in balanced for y in singles
                    for i in slots[x] & slots[abs(y)]), "earlier binary singleton contact")
    choices = [(order.index(len(incidence[x] & slots[y])), x, y)
               for x in singles for y in triples if incidence[x] & slots[y]]
    require(choices, "missing contact on mixed input")
    return "singleton-branch", min(choices)[1]


def examples(tree, point, cfg):
    names = set(INPUTS) | {f"ring-{n}" for n in range(2, cfg["limits"]["ring"]+1)}
    require(set(tree["examples"]) == names, "missing or unexpected comparison")
    support = {node["id"]: [e["powers"] for e in node["effects"]]
               for node in tree["control"] if node["kind"] == "branch"}
    comparison = {}

    def price(changes):
        return sum(prod(x**p for x, p in zip(point, powers)) for powers in changes)

    def verify_frontier(parent, frontier, evidence):
        before = features(parent, len(point))
        powers = [[x-y for x, y in zip(features(child, len(point)), before)] for _, child in frontier]
        require(encode(evidence["effects"]) == encode(powers), "wrong joint frontier")
        require(encode(evidence["penalties"]) == encode([p for p, _ in frontier]), "wrong joint penalties")
        return powers

    def baseline(rows, evidence):
        family, pivot = control_choice(rows, tree["order"])
        a, b = evidence["branch"]
        require(a == [pivot] and type(a[0]) is int and b == [-pivot] and type(b[0]) is int
                and len(evidence["steps"]) == 2, "invalid baseline split")
        children = []
        for (lit,), trace in zip(evidence["branch"], evidence["steps"]):
            raw = [(tuple(x for x in c if x != -lit), w) for c, w in rows if lit not in c]
            paid, child = cleanup(raw, trace)
            require(len(child) < len(rows), "nondecreasing baseline split")
            children.append((paid, child))
        changes = verify_frontier(rows, children, evidence)
        require(any(key.startswith(family+"/") for key in evidence["support"]) and evidence["support"] == [
            key for key, effects in support.items() if effects == [e[:6] for e in changes]],
            "not a supporting incidence trace")
        require(price(changes) <= 1, "overpriced baseline branch")
        return children

    common = ["branch", "steps", "effects", "support", "penalties"]
    for name, entry in tree["examples"].items():
        repeat = name.startswith("ring-")
        if repeat:
            expected = list(ring(tree["examples"]["five-0"]["source"], int(name[5:])))
            require(encode(entry["source"]) == encode(expected), "wrong ring construction")
        else:
            require(digest(entry["source"]) == INPUTS[name], "wrong comparison input")
        source = [(tuple(c), w) for c, w in entry["source"]]
        _, rows = cleanup(source, entry["cleanup"])
        rule = tree["extension"]
        while rule["kind"] == "test":
            rule = rule["yes" if test_on(rows, rule["test"]) else "no"]
        extended = rule["kind"] == "try"
        fields(entry, common+["source", "cleanup", "alternatives"]+
               (["trial"] if extended else [])+(["repeat"] if repeat else []))
        children = baseline(rows, entry)
        item = dict(baseline=str(price(entry["effects"])), support=entry["support"], alternatives={})
        if repeat:
            evidence = entry["repeat"]
            fields(evidence, ["continuations", "effects", "penalties"])
            require(len(evidence["continuations"]) == 2, "incomplete second step")
            joint = []
            for (paid, child), sub in zip(children, evidence["continuations"]):
                fields(sub, common)
                descendants = baseline(child, sub)
                require(sub["effects"] == entry["effects"], "not a repeated active row")
                joint.extend((paid+p, g) for p, g in descendants)
            powers = verify_frontier(rows, joint, evidence)
            require(price(powers) <= 1, "two-step sum exceeds common parent")
            item["repeat"] = dict(price=str(price(powers)), effects=powers)

        def evaluate(trial):
            fields(trial, ["program", "steps", "effects", "penalties"])
            action = trial["program"]
            program(action, cfg, cfg["limits"]["branch_depth"], cfg["limits"]["inspections"])
            frontier = list(calls(rows, action, trial["steps"]))
            return verify_frontier(rows, frontier, trial)

        for category, trial in entry["alternatives"].items():
            powers = evaluate(trial)
            action = trial["program"]
            require(category == ("two-step" if "then" in action else action["op"]), "wrong trial category")
            item["alternatives"][category] = dict(price=str(price(powers)), effects=powers)
        selected = entry["effects"]
        if extended:
            require(encode(entry["trial"]["program"]) == encode(rule["program"]), "changed selected action")
            selected = evaluate(entry["trial"])
            require(price(selected) <= 1, "guarded call sum exceeds the parent")
        comparison[name] = dict(item, chosen=str(price(selected)), effects=selected)
    return comparison


def replay(tree, report):
    if tree["kind"] == "open":
        return report.open_node(tree, ["priority"])
    cfg = report.config
    short = cfg["measure"] == SHORT_MEASURE
    fields(tree, ["kind", "working", "control", "order", "implications", "extension", "examples"] +
           (["short"] if short else []), ["attainment"] if cfg["domain"].get("marked") else [])
    require(tree["kind"] == "priority", "wrong measure")
    free = cfg["domain"]["policy"] == "free"
    rules(tree["extension"], cfg, cfg["limits"]["tests"])
    working, _ = verify(map(encode, tree["working"]), PRIORITY_PROFILE)
    control, prices = verify(map(encode, tree["control"]), PRIORITY_PROFILE)
    point = tuple(Fraction(*control["bases"][k]) for k in "qABCUV")
    reference = max(point[0], report.q) if short else report.q
    require(point[0] <= reference == Fraction(*working["q"]), "wrong working target")
    require(("dual" not in control) == free and "dual" not in working, "inapplicable supporting tangent")
    require(CONTACT in cfg["lemmas"], "missing contact implication")
    report.extra["contact_exclusions"] = contacts(tree)
    report.deps[CONTACT] = ["mixed-singleton"]
    if not free:
        require(tree["extension"] == {"kind": "fallback"}, "modified fixed system")
        report.extra["dual"] = control["dual"]
    bases = control["bases"]
    if short:
        from .short import replay as replay_short
        incidence = cfg["domain"].get("incidence", False)
        marked = cfg["domain"].get("marked", False)
        supporting_rows = {}
        point, prices, interval = replay_short(tree["short"], tree["control"], incidence=incidence,
                                               marked=marked, supporting_rows=supporting_rows)
        if "attainment" in tree:
            from .attainment import replay as realized
            report.extra["attainment"] = realized(tree, point, supporting_rows)
            report.extra["attained_constraints"] = len(supporting_rows)
        if marked:
            report.extra.update(marked_coordinate="up to two repeated-sign units on fives at maximum degree five",
                                five_preference=tree["short"]["selection"]["order"]+["singleton"],
                                five_orders=tree["short"]["selection"]["trials"])
        require(point[0] <= report.q, "short measure exceeds target")
        bases = tree["short"]["bases"]
        report.extra.update(control_q=str(Fraction(*control["q"])), working_q=str(reference),
                            short_scenarios=len(prices),
                            short_maximum=str(max(prices.values())), short_coordinate="width <= 2")
        if interval:
            report.extra["short_interval"] = interval
        if incidence:
            report.extra.update(incidence_exclusions=["cubic-unit/4/3"], private_short_loss_per_drop=2)
    for lemma in control["lemmas"]:
        name = "priority."+lemma["id"]
        require(name in cfg["lemmas"], "unavailable structural lemma")
        report.deps[name] = lemma["nodes"]
    report.manual = [["fallback"]]
    report.fixed_subtrees.append(["fallback"])
    report.manual_extra = control["nodes"]-1
    report.nodes = control["nodes"]
    maximum = max(prices.values())
    report.extra.update(origin="derived", full_synthesis=False, policy=cfg["domain"]["policy"],
                        fitted=str(point[0]), bases=bases,
                        active=[k for k, v in prices.items() if v == maximum],
                        comparison=examples(tree, point, cfg), families=control["families"],
                        bound_scope="conditional with checked mass guard" if free else "fixed system")
    report.leaf(["fallback"], "priority", maximum,
                policy_nodes=[r[0] for r in tree["control"][0]["policy"]["nodes"]])
    if tree["extension"]["kind"] != "fallback":
        def annotate(node, path):
            report.nodes += 1
            if node["kind"] == "test":
                for side in ("yes", "no"):
                    annotate(node[side], path+[[node["test"], side]])
            elif node["kind"] == "try":
                trial = node["program"]
                while trial is not None:
                    report.inspections += int(trial["op"] not in ("unit-dominance", "assign-both"))
                    report.nodes += 1
                    trial = trial.get("then")
                report.leaf(path, "guarded", Fraction(1), program=node["program"])

        annotate(tree["extension"], ["extension"])
        return Fraction(1)
    return maximum
