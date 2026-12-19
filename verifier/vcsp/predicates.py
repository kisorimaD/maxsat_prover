"""Finite incidence queries used as checked guards.

An open pattern describes the left side only. A partial substitution
can tie any of its roles to a signed role of the proposed action. There
is no search budget here: absence requires all bindings to fail.
"""

from collections import Counter
from itertools import combinations

from vcsp.core import fields, integer, literals, require
from vcsp.embedding import inspect, lit
from vcsp.pattern import names, validate, validate_window

from .steps import supports, validate_probe


def validate_query(test, subject=None):
    if "count" in test:
        from .counts import guard

        guard(test, subject["profile"] if subject else None)
        return
    if "window" in test:
        fields(test, "window", "exists")
        validate_window(test["window"])
    elif "pattern" in test:
        fields(test, "pattern", "bind", "outside", "exists")
        p = test["pattern"]
        validate(p)
        require(subject and p["profile"] == subject["profile"], "guard on a different profile")
        require(type(test["bind"]) is list, "expected role links")
        seen = set()
        for pair in test["bind"]:
            require(type(pair) is list and len(pair) == 2, "invalid role link")
            a, b = literals(pair)
            require(a in names(p) and a not in seen and abs(b) in names(subject), "unbound guard role")
            require(b > 0 or p["profile"] != "minones", "unary cost forbids inversion")
            seen.add(a)
        require(not test["outside"] or p["profile"] == "weighted", "unexpected guard")
        require(
            set(map(abs, literals(test["outside"]))) <= names(p) - set(p["private"]),
            "invalid outside guard role",
        )
    else:
        fields(test, "probe", "arity", "limit", "exists")
        validate_probe(test["probe"])
        integer(test["arity"], 1, 3)
        integer(test["limit"])
    require(type(test["exists"]) is bool, "expected query polarity")


def occurrences(f, p, outside=(), fixed=None):
    """Exhaust role assignments one literal at a time, then inject slots.

    Each candidate name is drawn from an actual occurrence in an input
    row of the right type. Port aliasing in Min-Ones and repeated literal
    multiplicities are checked by the final concrete witness check.
    """
    if f.profile != p["profile"]:
        return None
    private = set(p["private"])
    rows = p["rows"]
    keys = sorted(names(p))
    needed = Counter(abs(x) for _, body, _ in rows for x in body)
    degree = Counter(abs(x) for c in f.factors for x in c.args)
    choices = []
    for op, body, t in rows:
        lo, hi = p["tails"][t] if t else (0, 0)
        allowed = [
            i
            for i, c in enumerate(f.factors)
            if c.op == op and len(c.args) >= len(body) + lo and (hi is None or len(c.args) <= len(body) + hi)
        ]
        if not allowed:
            return None
        choices.append(allowed)
    order = sorted(range(len(rows)), key=lambda i: (len(choices[i]), -len(rows[i][1])))
    slots = [None] * len(rows)
    roles = dict(fixed or {})

    def visit(step):
        if step == len(order):
            match = dict(roles=[roles[k] for k in keys], positions=slots.copy())
            try:
                inspect(f, p, match, outside)
            except ValueError:
                return None
            yield match
            return
        i = order[step]
        for j in choices[i]:
            if j in slots:
                continue
            slots[i] = j
            yield from extend(step, rows[i][1], list(f.factors[j].args))
            slots[i] = None
        return None

    def extend(step, todo, available):
        if not todo:
            yield from visit(step + 1)
            return
        x, *rest = todo
        name = abs(x)
        if name in roles:
            value = lit(roles, x)
            if value not in available:
                return None
            available.remove(value)
            yield from extend(step, rest, available)
            return
        for v in set(available):
            value = v if x > 0 else -v
            if value < 0 and f.profile == "minones":
                continue
            if name in private and degree[abs(v)] != needed[name]:
                continue
            if any(
                abs(w) == abs(v) and (name in private or k in private or f.profile != "minones")
                for k, w in roles.items()
            ):
                continue
            roles[name] = value
            left = available.copy()
            left.remove(v)
            yield from extend(step, rest, left)
            del roles[name]
        return None

    yield from visit(0)


def occurrence(f, p, outside=(), fixed=None):
    return next(occurrences(f, p, outside, fixed), None)


def applicable(entry, formula, match=None):
    for query in entry["tests"]:
        if "count" in query:
            from .counts import check_guard

            if not check_guard(formula, query):
                return False
            continue
        if "window" in query:
            from .windows import occurrence as find_window

            yes = find_window(formula, query["window"]) is not None
        elif "pattern" in query:
            if query["bind"]:
                require(match is not None, "pattern guard needs a binding")
                roles = dict(zip(sorted(names(entry["rule"]["pattern"])), match["roles"], strict=True))
                fixed = {a: lit(roles, b) for a, b in query["bind"]}
            else:
                fixed = {}
            yes = occurrence(formula, query["pattern"], query["outside"], fixed) is not None
        else:
            scope = supports(formula, query["probe"])
            yes = any(
                len(set().union(*c)) <= query["limit"] for c in combinations(scope.values(), query["arity"])
            )
        if yes != query["exists"]:
            return False
    return True
