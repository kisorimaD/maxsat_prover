"""Check two-variable rewrites without loading the generator or its table."""

from dataclasses import replace
from functools import lru_cache
from itertools import product

from ..formula import Clause, Formula, is_id, is_literal, require_fields
from ..semantic import add, extremum, substitute

PROFILE = "weighted-fold-v2"
OBJECTIVE = "maximize-reward"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def minimal(family):
    return {s for s in family if not any(t < s for t in family)}


def supports(heads, variables):
    for signs in product((-1, 1), repeat=len(variables)):
        true = {v * s for v, s in zip(variables, signs)}
        yield frozenset(i for i, head in heads.items() if true.isdisjoint(head))


def minimum_size(family):
    # Distinct nonempty cofactors cannot share an output disjunction.
    slots = set().union(*family)
    return len({frozenset(s - {i} for s in family if i in s) for i in slots})


def check_groups(heads, internal, groups, occupied):
    """Certify equality for all weights independently of length optimality."""
    require(isinstance(groups, list), "expected group list")
    used, selectors, output = set(), set(), {}
    for i, group in enumerate(groups):
        require_fields(group, {"ids", "head"}, "fold group")
        ids, head = group["ids"], group["head"]
        require(isinstance(ids, list) and ids, "empty group")
        for cid in ids:
            require(type(cid) is int and cid in heads and cid not in used, "invalid or repeated slot")
            used.add(cid)
        require(isinstance(head, list) and all(map(is_literal, head)), "invalid selector head")
        variables = set(map(abs, head))
        require(len(head) == len(variables) and variables.isdisjoint(occupied), "selector collision")
        selectors.update(variables)
        output[i] = head
    require(len(selectors) <= 2, "too many selectors")

    def degrees(rows, ids):
        return sorted([sum(v in h or -v in h for h in rows.values()) for v in ids]
                      + [0] * (2 - len(ids)))

    require(all(a <= b for a, b in zip(degrees(output, selectors), degrees(heads, internal))),
            "selector degree increased")
    expected = minimal(set(supports(heads, internal)))
    expanded = {frozenset(choice) for false in supports(output, selectors)
                for choice in product(*(groups[i]["ids"] for i in false))}
    require(minimal(expanded) == expected, "different fold antichain")


@lru_cache(None)
def domain():
    # Independently enumerate multiplicities subject to the two degree bounds.
    signs = "-0+"
    words = [a + b for a in signs for b in signs if a + b != "00"]
    order = {w: i for i, w in enumerate(words)}
    result = set()

    def visit(i, rows, x, y):
        if i < len(words):
            a, b = words[i]
            for count in range(6):
                u, v = x + count * (a != "0"), y + count * (b != "0")
                if max(u, v) > 5:
                    break
                visit(i + 1, rows + [words[i]] * count, u, v)
            return
        if min(x, y) < 3 or x + y == len(rows):
            return
        if any("+" not in col or "-" not in col for col in zip(*rows)):
            return
        current = [order[w] for w in rows]
        for swap, sx, sy in product(range(2), repeat=3):
            variant = []
            for word in rows:
                a, b = word[::(-1 if swap else 1)]
                if sx:
                    a = signs[2 - signs.index(a)]
                if sy:
                    b = signs[2 - signs.index(b)]
                variant.append(order[a + b])
            if sorted(variant) < current:
                return
        result.add(" ".join(rows))

    visit(0, [], 0, 0)
    return frozenset(result)


def decode(word, start):
    require(isinstance(word, str) and len(word) == 2 and set(word) <= set("-0+"), "bad head")
    return [(start + i) * (1 if s == "+" else -1) for i, s in enumerate(word) if s != "0"]


def check_catalog(data):
    require_fields(data, {"format", "objective", "rules"}, "catalog")
    require(data["format"] == PROFILE and data["objective"] == OBJECTIVE, "bad fold format")
    rules = data["rules"]
    require(isinstance(rules, dict) and set(rules) == domain(), "incomplete catalog")
    strict = 0
    for key, rule in rules.items():
        require_fields(rule, {"minimum", "groups", "heads"}, "rule")
        heads = {i: decode(w, 1) for i, w in enumerate(key.split())}
        require(isinstance(rule["groups"], list) and isinstance(rule["heads"], list)
                and len(rule["groups"]) == len(rule["heads"]), "group count mismatch")
        groups = [dict(head=decode(h, 3), ids=g) for h, g in zip(rule["heads"], rule["groups"])]
        check_groups(heads, [1, 2], groups, {1, 2})
        minimum = minimum_size(minimal(set(supports(heads, [1, 2]))))
        require(type(rule["minimum"]) is int and rule["minimum"] == minimum == len(groups),
                "incorrect minimum")
        strict += minimum < len(heads)
    return len(rules), strict


def fold(formula, internal, groups):
    require(isinstance(internal, list) and len(internal) == 2 and all(map(is_id, internal))
            and internal[0] != internal[1], "bad internal variables")
    clauses = {c.id: c for c in formula.clauses}
    heads = {c.id: [lit for lit in c.literals if abs(lit) in internal] for c in formula.clauses}
    heads = {cid: h for cid, h in heads.items() if h}
    require(any(len(h) == 2 for h in heads.values()), "nonadjacent internal variables")
    for v in internal:
        signs = [lit for h in heads.values() for lit in h if abs(lit) == v]
        require(3 <= len(signs) <= 5 and v in signs and -v in signs, "outside fold domain")
    occupied = {abs(lit) for c in formula.clauses for lit in c.literals}
    check_groups(heads, internal, groups, occupied)
    require(len(groups) < len(heads), "fold must shorten the block")
    kept = [c for c in formula.clauses if c.id not in heads]
    unused = set(heads)
    terms = []
    for i, group in enumerate(groups):
        literals = list(group["head"])
        tails = {}
        weight = None
        for cid in group["ids"]:
            unused.remove(cid)
            c = clauses[cid]
            literals.extend(lit for lit in c.literals if abs(lit) not in internal)
            tails.update(c.tails)
            if weight is None:
                weight = c.weight
            else:
                terms.append(extremum("max", weight, c.weight))
                weight = extremum("min", weight, c.weight)
        kept.append(Clause(formula.next_id + i, tuple(literals), tuple(sorted(tails.items())), weight))
    terms.extend(clauses[cid].weight for cid in sorted(unused))
    residual, offset = substitute(Formula(formula.next_id + len(groups), tuple(kept)), {})
    return residual, add(terms + [offset])


def guard_delete(formula, guard):
    require(isinstance(guard, list) and len(guard) == 3 and is_literal(guard[0])
            and all(map(is_id, guard[1:])), "bad guard")
    x, y, cid = guard
    positions = [c for c in formula.clauses if y in c.literals or -y in c.literals]
    require(abs(x) != y and any(c.id == cid for c in positions)
            and all(x in c.literals for c in positions), "unguarded occurrence")
    clauses = tuple(replace(c, literals=tuple(lit for lit in c.literals if lit != x))
                    if c.id == cid else c for c in formula.clauses)
    return Formula(formula.next_id, clauses), 0


def check_two_tail(cert):
    """Independently maximize reward for each of the four observed tail masks."""
    require_fields(cert, {"format", "objective", "source", "comparison", "output", "offset",
                          "recovery"}, "two-tail certificate")
    require(cert["format"] == "weighted-two-tail-v2" and cert["objective"] == OBJECTIVE
            and type(cert["offset"]) is int, "invalid two-tail header")

    def validate(rows):
        require(isinstance(rows, list), "invalid two-tail rows")
        variables, tails = set(), []
        for r in rows:
            require_fields(r, {"head", "weight", "tails"}, "two-tail row")
            require(is_id(r["weight"]) and isinstance(r["head"], list)
                    and all(map(is_literal, r["head"])) and isinstance(r["tails"], list)
                    and all(map(is_id, r["tails"])), "invalid two-tail row")
            variables.update(map(abs, r["head"]))
            tails.extend(r["tails"])
        require(len(set(tails)) == len(tails), "repeated tail")
        return variables, tails

    src, dst = cert["source"], cert["output"]
    internal, tails = validate(src)
    selectors, used = validate(dst)
    require(len(tails) == 2 and all(len(r["tails"]) <= 1 and r["head"] for r in src)
            and set(used) <= set(tails) and selectors.isdisjoint(internal) and len(selectors) <= 2,
            "invalid two-tail domain")
    require(isinstance(cert["recovery"], list) and len(cert["recovery"]) == 4, "missing recovery")
    scores = []
    for mask, witness in enumerate(cert["recovery"]):
        true = {t for i, t in enumerate(tails) if not mask & (1 << i)}

        def score(rows, assignment):
            return sum(r["weight"] for r in rows if true.intersection(r["tails"])
                       or assignment.intersection(r["head"]))

        def optimum(rows, variables):
            return max(score(rows, set(values)) for values in product(*[(v, -v) for v in variables]))

        require(isinstance(witness, list) and all(map(is_literal, witness))
                and len(witness) == len(internal) and set(map(abs, witness)) == internal,
                "invalid recovery assignment")
        best = optimum(src, internal)
        require(best == score(src, set(witness)) == cert["offset"] + optimum(dst, selectors),
                "two-tail optimum mismatch")
        scores.append(best)
    diff = scores[1] + scores[2] - scores[0] - scores[3]
    require(cert["comparison"] == ("<" if diff < 0 else ">" if diff > 0 else "="),
            "incorrect weight comparison")
