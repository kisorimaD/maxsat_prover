"""Replay a proposed refutation on a native instance, ignoring boundary costs.

The rule here is a conjecture. Never pass it through library() as an
established identity. Enumerate the actual parent and every whole child.
"""

from vcsp.core import INF, Formula, encoded, fields, require
from vcsp.embedding import inspect, instantiate
from vcsp.pattern import LIMIT, RULE

from .counts import left, validate_left
from .local import check_syntax
from .predicates import applicable, validate_query


def minimum(f):
    """Enumerate gate penalties on actual names independently of Formula.optimum."""
    variables = sorted(f.variables)
    require(len(variables) <= LIMIT, "concrete verification limit exceeded")
    if f.offset == INF:
        return INF, None
    bits = {x: 1 << i for i, x in enumerate(variables)}
    terms = []
    for c in f.factors:
        # The penalty is incurred when all OR arguments are false or
        # at least one AND argument is false. Repetitions cost only once.
        require(c.op in ("or", "and"), "expected native gates")
        pos = {x for x in c.args if x > 0}
        neg = {-x for x in c.args if x < 0}
        terms.append((c.op == "or", sum(bits[x] for x in pos), sum(bits[x] for x in neg), c.cost))
    best, choice = INF, None
    for assignment in range(1 << len(bits)):
        value = f.offset + (assignment.bit_count() if f.profile == "minones" else 0)
        for disjunction, pos, neg, penalty in terms:
            if disjunction:
                violated = not (assignment & pos or ~assignment & neg)
            else:
                violated = ~assignment & pos or assignment & neg
            if violated:
                value += penalty
                if value >= best:
                    break
        if value < best:
            best, choice = value, [x for x in variables if bits[x] & assignment]
    return best, choice


def replay(doc):
    fields(doc, "format", "rule", "outside", "tests", "input", "match")
    require(doc["format"] == "vcsp-refutation-1", "unknown refutation")
    rule = doc["rule"]
    fields(rule, "format", "pattern", "actions")
    p, actions = rule["pattern"], rule["actions"]
    require(rule["format"] == RULE and check_syntax(p, actions), "illegal transition")
    validate_left(left(doc))
    require(type(doc["tests"]) is list, "expected conditions")
    for test in doc["tests"]:
        validate_query(test, p)
    f = Formula.parse(doc["input"])
    f.native()
    ceiling = 0 if f.profile == "minones" else sum(c.cost for c in f.factors)
    require(f.offset == 0 and f.ceiling == ceiling, "expected native input constants")
    match = doc["match"]
    inspect(f, p, match, doc["outside"])
    require(applicable(doc, f, match), "proposed example violates a precondition")
    before, ones = minimum(f)
    branches = []
    for a in actions:
        g = instantiate(f, p, a, match, doc["outside"])
        value, assignment = minimum(g)
        branches.append((value, assignment))
    after = min(x for x, _ in branches)
    require(before != after, "same optimum on the proposed example")
    return dict(
        status="verified",
        scope="counterexample",
        profile=f.profile,
        equivalent=False,
        before=encoded(before),
        after=encoded(after),
        parent_true=ones,
        branches=[dict(value=encoded(x), true=y) for x, y in branches],
    )
