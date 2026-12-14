"""Replay concrete cleanup witnesses. All offsets are unsatisfied weight."""
from ..formula import is_id, is_literal, require_fields


def require(ok, what):
    if not ok:
        raise ValueError(what)


def snapshot(data):
    require_fields(data, {"next_id", "clauses"}, "cleanup formula")
    rows = {}
    for c in data["clauses"]:
        require_fields(c, {"id", "literals", "tails", "weight"}, "cleanup clause")
        require_fields(c["weight"], {"integer"}, "concrete weight")
        weight = c["weight"]["integer"]
        require(is_id(c["id"]) and c["id"] not in rows and not c["tails"] and
                all(map(is_literal, c["literals"])) and isinstance(weight, str) and
                weight.isdecimal() and int(weight) > 0, "invalid concrete clause")
        rows[c["id"]] = tuple(c["literals"]), int(weight)
    return rows


def replay(source, data):
    """Check equivalence and the matching invariant, independent of tie breaking."""
    rows = {i: (tuple(c), w) for i, (c, w) in enumerate(source, 1)}
    fresh = len(rows)+1
    paid = 0

    def normalize():
        nonlocal paid
        for cid, (c, w) in list(rows.items()):
            if not c:
                paid += w
                del rows[cid]
            elif set(c).intersection(-v for v in c):
                del rows[cid]
            else:
                rows[cid] = tuple(sorted(set(c))), w

    def normalize_if_needed():
        if not any(not c or len(set(map(abs, c))) < len(c) for c, _ in rows.values()):
            normalize()

    normalize_if_needed()
    for step in data["trace"]:
        require_fields(step, {"rule", "penalty", "literals", "matching", "block"}, "cleanup transition")
        block = snapshot(step["block"])
        rule, truths = step["rule"], step["literals"]
        require(block and all(rows.get(i) == row for i, row in block.items()), "stale cleanup block")
        require(isinstance(truths, list) and all(map(is_literal, truths)), "invalid cleanup assignment")
        before = paid
        if rule == "normalize":
            require(set(block) == {cid for cid, (c, _) in rows.items()
                                   if not c or len(set(map(abs, c))) < len(c)}, "normalization support")
            normalize()
        elif rule == "duplicates":
            for cid, (c, w) in block.items():
                target = next((i for i, (body, _) in rows.items() if i not in block and c == body), None)
                require(target is not None, "lost duplicate")
                rows[target] = c, rows[target][1] + w
                del rows[cid]
        elif rule == "opposite":
            require(len(block) == 2, "unit pair")
            (a, (x, p)), (b, (y, q)) = block.items()
            require(len(x) == 1 and y == (-x[0],), "opposite units")
            paid += min(p, q)
            del rows[a], rows[b]
            if p != q:
                rows[a if p > q else b] = (x if p > q else y), abs(p-q)
        elif rule in ("pure", "resolve11", "autarky"):
            variables = set(map(abs, truths))
            require(variables and len(variables) == len(truths), "repeated assignment")
            require(set(block) == {i for i, (c, _) in rows.items() if variables.intersection(map(abs, c))},
                    "external occurrence in cleanup witness")
            for cid in block:
                del rows[cid]
            if rule == "resolve11":
                require(len(block) == 2 and len(variables) == 1, "resolution arity")
                (x, p), (y, q) = block.values()
                v = truths[0]
                require((v in x and -v in y) or (-v in x and v in y), "resolution signs")
                rows[fresh] = tuple(lit for lit in x+y if abs(lit) != abs(v)), min(p, q)
                fresh += 1
                normalize_if_needed()
            elif rule == "pure":
                require(len(truths) == 1 and all(truths[0] in c for c, _ in block.values()), "not pure")
            else:
                matching = dict(step["matching"])
                require(len(matching) == len(step["matching"]) == len(block) and
                        set(matching.values()) == set(block) and set(matching) == variables and
                        all(v in block[matching[abs(v)]][0] for v in truths), "invalid autarky")
        else:
            raise ValueError("unknown cleanup rule")
        require(step["penalty"] == paid-before, "incorrect cleanup offset")
    require(rows == snapshot(data["formula"]) and data["formula"]["next_id"] == fresh
            and paid == data["penalty"], "wrong cleaned snapshot or penalty")
    variables = {abs(v) for c, _ in rows.values() for v in c}
    injection = dict(data["injection"])
    require(set(injection) == variables and len(injection) == len(data["injection"]) ==
            len(set(injection.values())) and all(i in rows and v in map(abs, rows[i][0])
                                                for v, i in injection.items()), "invalid injection")
    bodies = {c for c, _ in rows.values()}
    require(len(bodies) == len(rows) and all(len(c) != 1 or (-c[0],) not in bodies for c in bodies),
            "unclean duplicates or units")
    for v in variables:
        pos, neg = (sum(lit in c for c in bodies) for lit in (v, -v))
        require(pos and neg and pos+neg >= 3, "unclean degree")


def restore(data, true_variables):
    """Invert recorded reductions given any assignment to the final formula."""
    answer = set(true_variables)
    for step in reversed(data["trace"]):
        literals = step["literals"]
        if step["rule"] == "resolve11":
            v = literals[0]
            block = snapshot(step["block"])
            def penalty(value):
                return sum(w for c, w in block.values() if not any(
                    (value if abs(lit) == v else abs(lit) in answer) == (lit > 0) for lit in c))
            literals = [v if penalty(True) < penalty(False) else -v]
        for lit in literals:
            if lit > 0:
                answer.add(lit)
            else:
                answer.discard(-lit)
    return answer
