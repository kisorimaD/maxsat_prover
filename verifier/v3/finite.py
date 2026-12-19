"""Finite replay by direct combinations, independent of the C++ bench quotient."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb

from synthesis.language import encode, fields, integer, require, tests
from verifier.formula import Clause, Formula
from verifier.semantic import check_cover, group_images, substitute
from verifier.v2.fold import fold, minimal, minimum_size, supports
from .decision import compare, frozen, validate_selection, validate_test

LANE = (1 << 18)-1


def catalogue(n, width):
    clauses = []
    for k in range(1, min(n, width)+1):
        for vs in combinations(range(1, n+1), k):
            for row in product(*[(v, -v) for v in vs]):
                clauses.append(row)
    return sorted(clauses, key=lambda c: sum((1 if x > 0 else 2)*3**(abs(x)-1) for x in c))


def code(row):
    # Six counters per variable. No field can overflow with m <= 6.
    total = 0
    for v in row:
        bit = 1 << (18*(abs(v)-1)+3*(v < 0))
        total += bit
        if len(row) <= 2:
            total += bit << (6*len(row))
    return total


def instances(cfg, raw, stats):
    d = cfg["domain"]
    w = len(d["weights"])
    choose = combinations_with_replacement if d["repeats"] else combinations
    counts = [comb(w+r-1, r) for r in range(1+max(d["clauses"]))] if d["repeats"] and w > 1 else None
    signed = any(p[1] in ("positive", "negative") for p in tests(cfg))

    @lru_cache(None)
    def variable(x):
        p, n, up, un, bp, bn = (x >> i & 7 for i in range(0, 18, 3))
        rare = (1 if up else 2 if bp else 3) if p == 1 else (
            (1 if un else 2 if bn else 3) if n == 1 else 0)
        if not raw and not signed and (p, up) < (n, un):
            p, n, up, un = n, p, un, up
        return p, n, up, un, rare, bp+bn

    for n in d["variables"]:
        clauses = catalogue(n, d["width"])
        words = [code(row) for row in clauses]
        decode = dict(zip(words, clauses))
        one = sum(1 << (18*j) for j in range(n))
        for m in d["clauses"]:
            numbers = [0]*4
            bucket = Counter()
            first = {}
            constant = w**m
            for sample in choose(words, m):
                mult = constant
                if counts:
                    # Combinations group equal bodies. A run of r copies
                    # has C(w+r-1, r) distinct unordered weightings.
                    last, run, mult = sample[0], 1, 1
                    for body in sample[1:]:
                        if body == last:
                            run += 1
                        else:
                            mult *= counts[run]
                            last, run = body, 1
                    mult *= counts[run]
                total = sum(sample)
                nonzero = total | (total >> 1) | (total >> 2)
                if nonzero & (nonzero >> 3) & one != one:
                    numbers[int((nonzero | (nonzero >> 3)) & one == one)] += mult
                    continue
                high = (total >> 1) | (total >> 2)
                if (high | (high >> 3)) & one != one:
                    numbers[2] += mult
                    continue
                numbers[3] += mult
                signature = tuple(variable(total >> (18*j) & LANE) for j in range(n))
                if raw:
                    yield signature, m, tuple(decode[x] for x in sample), mult
                else:
                    first.setdefault(signature, sample)
                    bucket[signature] += mult
            stats[f"{n}/{m}"] = dict(zip(("unused", "pure", "resolve11", "kept"), numbers))
            for signature, count in bucket.items():
                yield signature, m, tuple(decode[x] for x in first[signature]), count


def matches(data, test):
    p, n, _, _, length, contacts = data
    values = {"positive": p, "negative": n, "degree": p+n, "majority": max(p, n),
              "minority": min(p, n), "rare-length": length, "binary-contacts": contacts}
    return compare(values[test[1]], test[2], test[3])


def relative(rows, names):
    # Explicit variables occupy 1..k, with the polarity observed at selection.
    mapping = {abs(x): (i if x > 0 else -i) for i, x in enumerate(names, 1)}
    for v in sorted({abs(l) for row in rows for l in row}-mapping.keys()):
        mapping[v] = len(mapping)+1
    return tuple(tuple(sorted(mapping[abs(l)]*(1 if l > 0 else -1) for l in c)) for c in rows)


def visible(rows, names):
    layout = []
    for c in rows:
        signed = tuple(i+1 if x in c else -i-1 for i, x in enumerate(names) if x in c or -x in c)
        if signed:
            layout.append((signed, [l for l in c if l not in names and -l not in names]))
    return layout


def partition(groups, rows, variables, depth):
    if len(groups) == 1:
        return groups[0] == rows
    if not depth:
        return False
    for v in variables:
        halves = [{r for r in rows if (r >> v) & 1 == bit} for bit in (0, 1)]
        sub = [[g for g in groups if g <= half] for half in halves]
        if all(sub) and sum(map(len, sub)) == len(groups) and all(
                partition(gs, half, variables-{v}, depth-1) for half, gs in zip(halves, sub)):
            return True
    return False


def check_minority(groups, heads, k):
    require(len(groups) == 2, "wrong restricted branch arity")
    for x in range(1, k+1):
        for pivot in (x, -x):
            opposite = [row for row in heads if -pivot in row]
            if len(opposite) != 1:
                continue
            other = [v for v in opposite[0] if v != -pivot and abs(v) <= k]
            column = lambda lit: {r for r in range(1 << k) if bool(r >> (abs(lit)-1) & 1) == (lit > 0)}
            if groups[0] == column(pivot):
                for size in range(1, len(other)+1):
                    for subset in combinations(other, size):
                        if groups[1] == column(-pivot).intersection(*(column(-l) for l in subset)):
                            return
    raise ValueError("unproved minority restriction")


@lru_cache(32768)
def shortest_block(pattern):
    family = minimal(set(supports(dict(enumerate(pattern)), (1, 2))))
    return minimum_size(family)


def price_of(node, rows, names, descriptor, cfg, q):
    k = len(names)
    if node["kind"] == "pair-fold":
        require("fold" in cfg["actions"] and k >= 2, "unavailable fold")
        heads = [row for row in relative(rows, names[:2]) if any(abs(x) <= 2 for x in row)]
        formula = Formula(len(heads)+1, tuple(Clause(i, c, (), ("input", i)) for i, c in enumerate(heads, 1)))
        require(all(abs(s) in (5, 6) for g in node["groups"] for s in g["head"]), "nonfresh selector")
        child, _ = fold(formula, [1, 2], node["groups"])
        # A semantically correct rewrite can still be outside this finite
        # catalogue. Distinct nonempty cofactors require distinct slots.
        pattern = tuple(tuple(x for x in h if abs(x) <= 2) for h in heads)
        require(len(node["groups"]) == shortest_block(pattern), "nonminimum finite fold")
        drop = len(heads)-len(child.clauses)
        require(drop > 0, "fold rank")
        return q**-drop
    op = node["op"]
    require(op in cfg["actions"] and op != "fold", "unavailable finite action")
    groups = node["groups"]
    require(type(groups) is list and groups and all(type(g) is list and g and
            all(type(r) is int and 0 <= r < 1 << k for r in g) and len(g) == len(set(g)) for g in groups),
            "invalid row mask")
    if k == 1:
        require(op in ("assign-both", "group-cover") and sorted(groups) == [[0], [1]], "uncovered assignment")
        p, n, up, un, *_ = descriptor
        return q**-(p+un) + q**-(n+up)
    heads = relative(rows, names)
    variables = list(range(1, k+1))
    formula = Formula(len(heads)+1, tuple(Clause(i, c, (), ("input", i)) for i, c in enumerate(heads, 1)))
    sets = list(map(set, groups))
    if op == "assign-both":
        require(partition(sets, set(range(1 << k)), set(range(k)), cfg["limits"]["branch_depth"]+1),
                "not a permitted assignment tree")
    if op == "minority":
        check_minority(sets, heads, k)
    check_cover(formula, variables, set.union(*sets))
    total = Fraction(0)
    for group in groups:
        child, _ = substitute(formula, group_images(variables, group))
        drop = len(heads)-len(child.clauses)
        require(drop > 0, "nondecreasing finite action")
        total += q**-drop
    return total


def replay(root, report):
    cfg = report.config
    fields(root, ["kind", "normalization", "tree"])
    require(root["kind"] == "bench", "expected finite domain")
    tree = root["tree"]
    paths, outcomes, used, worst, counts = {}, {}, set(), {}, Counter()
    leaves = {}

    def shape(node, index, sources, binding, inspections, path, manual, local=False):
        report.nodes += 1
        paths[id(node)] = path
        fixed = frozen(node, manual, path, report)
        kind = node["kind"]
        if kind == "impossible":
            fields(node, ["kind"])
            return
        if kind == "open":
            report.open_node(node, path)
        elif kind == "test" and not local:
            atom = validate_test(node, binding, index, cfg)
            for name in ("yes", "no"):
                labels = sources | {node["witness"]} if name == "yes" and atom[0] == "exists-variable" else sources
                shape(node[name], index+1, labels, binding, inspections, path+[[atom, name]], fixed.get(name))
        elif kind == "select" and not local:
            validate_selection(node, sources, cfg)
            shape(node["next"], index, sources, node["source"], inspections,
                  path+[["select", node["source"], node["by"]]], fixed.get("next"))
        else:
            require(binding and binding == node["binding"], "wrong finite binding")
            start_nodes = report.nodes
            if kind == "observe":
                fields(node, ["kind", "op", "binding", "site", "children"])
                require(inspections > 0 and node["op"] in cfg["inspect"], "invalid finite observation")
                integer(node["site"], 0, 5)
                report.inspections += 1
                edges = outcomes[id(node)] = {}
                for edge in node["children"]:
                    fields(edge, ["choice", "child"])
                    key = encode(edge["choice"])
                    require(key not in edges, "repeated finite observation")
                    edges[key] = edge["child"]
                    shape(edge["child"], index, sources, binding, inspections-1,
                          path+[[node["op"], node["site"], edge["choice"]]], None, True)
            else:
                require(kind in ("products", "pair-fold"), "unknown finite rule")
                fields(node, ["kind", "binding", "groups"]+([] if kind == "pair-fold" else ["op"]))
                report.nodes += 1 if kind == "pair-fold" else len(node["groups"])
                leaves[id(node)] = node
            if fixed:
                report.manual_extra += report.nodes - start_nodes

    shape(tree, 0, set(), None, cfg["limits"]["inspections"], [], cfg.get("fixed"))
    stats = {}
    seen = 0
    witness = None
    # With one visible bit the only legal positive-progress products are
    # the two singleton rows. Even an oracle that could pick any centre
    # separately on every input must pay at least the cheaper centre there.
    # This lower bound does not require trusting the search or its cache.
    one_bit = ("expose-neighbour" not in cfg["inspect"] or cfg["limits"]["inspections"] == 0
               or cfg["limits"]["variables"] == 1)
    lower, lower_rows = Fraction(0), None
    hardest, bound = Fraction(0), None
    terms = [report.q**-i for i in range(7)]
    exposure = None
    if outcomes and not one_bit and cfg["limits"]["inspections"] == 1 and not (
            cfg["limits"]["tests"] and tests(cfg)):
        from .finite_bound import OneExposure
        exposure = OneExposure(cfg, terms)
    for signature, m, rows, mult in instances(cfg, bool(outcomes), stats):
        if "signature" in cfg["domain"]:
            profile = sorted([max(cell[:2]), min(cell[:2])] for cell in signature)
            if profile != cfg["domain"]["signature"]:
                continue
        seen += mult
        if exposure is not None:
            exposure.update(signature, rows)
        node = tree
        witnesses = {"all": list(range(len(signature)))}
        selected, names = None, []
        while True:
            used.add(id(node))
            kind = node["kind"]
            if kind == "select":
                eligible = witnesses[node["source"]]
                if node["by"] == "first":
                    selected = min(eligible)
                else:
                    selected = min(eligible, key=lambda v: (-sum(signature[v][:2]), v))
                p, n = signature[selected][:2]
                names = [(selected+1)*(1 if p >= n else -1)]
                node = node["next"]
            elif kind == "test":
                atom = node["test"]
                if atom[0] == "formula":
                    yes = compare(m, atom[2], atom[3])
                elif atom[0] == "selected":
                    yes = matches(signature[selected], atom)
                else:
                    candidates = [i for i, v in enumerate(signature) if matches(v, atom)]
                    yes = bool(candidates)
                    if yes:
                        witnesses[node["witness"]] = candidates
                node = node["yes" if yes else "no"]
            elif kind == "observe":
                view = visible(rows, names)
                require(node["site"] < len(view), "absent finite inspection site")
                tail = view[node["site"]][1]
                outcome = "nonempty" if tail else "empty"
                if node["op"] == "expose-neighbour":
                    require(len(names) < cfg["limits"]["variables"], "variable limit")
                    if tail:
                        names.append(tail[0])
                        outcome = [h for h, _ in visible(rows, names)]
                require(encode(outcome) in outcomes[id(node)], "missing finite observation")
                node = outcomes[id(node)][encode(outcome)]
            elif kind == "open":
                break
            else:
                require(kind != "impossible", "discarded reachable case")
                cost = price_of(node, rows, names, signature[selected], cfg, report.q)
                if not one_bit and exposure is None and len(signature) <= 3 and cost >= hardest:
                    # Two inputs attaining the same upper price can have
                    # very different lower bounds if only one admits a fold.
                    # One tight witness suffices, independently of search.
                    if bound is None or cost > hardest or ("fold" in cfg["actions"] and Fraction(bound["price"]) < cost):
                        from .finite_bound import full_information
                        bound = full_information(rows, cfg, terms, bound)
                        hardest = cost
                if one_bit and cost > lower:
                    best_centre = min(terms[p+un]+terms[n+up] for p, n, up, un, *_ in signature)
                    if best_centre > lower:
                        lower, lower_rows = best_centre, rows
                if cost > 1:
                    # The first member of a quotient class is the first in
                    # ternary clause order. All its members have identical
                    # occurrence counts and prices. The minimum weight is
                    # legal on every slot, including repeated bodies.
                    key = (m, sum(map(len, rows)), len(signature), tuple(
                        sum((1 if x > 0 else 2)*3**(abs(x)-1) for x in c) for c in rows))
                    if witness is None or key < witness:
                        witness = key
                        report.extra["violation"] = dict(path=paths[id(node)], cost=str(cost),
                            action=node.get("op", node["kind"]),
                            input=[[c, min(cfg["domain"]["weights"])] for c in rows],
                            minimized_over="bench by m, occurrences, variables, ternary order and weight")
                worst[id(node)] = max(worst.get(id(node), 0), cost)
                counts[id(node)] += mult
                break
    require(seen > 0 and encode(stats) == encode(root["normalization"]), "wrong bench or normalization counts")
    require(all(key in used for key in leaves) and all(id(child) in used for choices in outcomes.values()
            for child in choices.values()), "unreachable finite leaf or invented outcome")
    report.extra.update(normalization=stats, inputs=seen)
    for i, node in leaves.items():
        report.leaf(paths[i], node.get("op", node["kind"]), worst[i], inputs=counts[i])
    if sum(counts.values()) != seen:
        return None
    maximum = max(worst.values())
    if exposure is not None:
        report.extra["bench_lower_bound"] = exposure.finish(maximum, report.nodes)
    if bound is not None:
        require(Fraction(bound["price"]) <= maximum, "full-information bound exceeds the candidate")
        report.extra["bench_lower_bound"] = dict(bound, tight=Fraction(bound["price"]) == maximum)
    if lower_rows is not None:
        # Reconstruct both signed drops from actual clauses rather than
        # copying the quotient's possibly sign-swapped descriptor.
        centres = []
        for v in sorted({abs(l) for c in lower_rows for l in c}):
            drops = [sum(x in c or c == (-x,) for c in lower_rows) for x in (v, -v)]
            centres.append(dict(variable=v, drops=drops, cost=str(sum(terms[i] for i in drops))))
        require(min(Fraction(c["cost"]) for c in centres) == lower <= maximum, "wrong centre lower bound")
        # All nonempty one-bit strategies need a selector, a product node
        # and two calls. A four-node tie is therefore size-optimal too.
        report.extra["bench_lower_bound"] = dict(
            price=str(lower), input=[[c, min(cfg["domain"]["weights"])] for c in lower_rows],
            centres=centres, minimum_nodes=4, tight=lower == maximum,
            price_and_size_optimal=lower == maximum and report.nodes == 4)
    return maximum
