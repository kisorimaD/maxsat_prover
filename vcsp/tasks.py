"""Declarative Boolean cost languages. Names are labels, never dispatch keys."""

from itertools import product
from pathlib import Path

from .core import (
    INF,
    CostSum,
    Factor,
    Formula,
    encoded,
    fields,
    integer,
    literals,
    load_instance,
    loads,
    price,
    rational,
    require,
    total,
)

POLICY = "vcsp-task-policy-1"
REFERENCE = "enumerate"


def parameter(x):
    return isinstance(x, str) and x.startswith("$") and x[1:].isidentifier()


def constant(x):
    v = price(x)
    require(v >= 0, "negative cost")
    return v


def validate_terms(terms, where):
    names = {x for x in terms if parameter(x)}
    for term in terms:
        if not parameter(term):
            constant(term)
    require(type(where) is list, "expected a list of table conditions")
    for test in where:
        require(type(test) is list and len(test) == 3, "expected [sum, relation, sum]")
        left, relation, right = test
        require(relation in ("<=", "==", ">="), "unknown relation")
        for side in (left, right):
            require(type(side) is list, "expected sum of terms")
            for x in side:
                if parameter(x):
                    require(x in names, "unbound table parameter")
                else:
                    constant(x)


def bind(terms, params, where=()):
    names = {x for x in terms if parameter(x)}
    require(type(params) is dict and set(params) == names, f"expected parameters {sorted(names)}")
    env = {k: constant(v) for k, v in params.items()}

    def value(x):
        return env[x] if parameter(x) else constant(x)

    for left, relation, right in where:
        a, b = total(map(value, left)), total(map(value, right))
        require({"<=": a <= b, "==": a == b, ">=": a >= b}[relation], "table condition failed")
    return tuple(map(value, terms))


def gate(spec):
    """Recognize fixed OR/AND tables as well as gates of unbounded width."""
    if "table" not in spec:
        return spec["op"], spec["cost"]
    table = spec["table"]
    active = [k for k, v in table.items() if parameter(v) or constant(v)]
    if not active or any(parameter(table[k]) for k in active):
        return None
    cost = constant(table[active[0]])
    if cost != INF and cost.denominator != 1:
        return None
    if active == ["0" * len(active[0])]:
        return "or", encoded(cost)
    if len(active) == len(table) - 1 and all("0" in k and constant(table[k]) == cost for k in active):
        return "and", encoded(cost)
    return None


def widths(spec):
    if "table" in spec:
        width = len(next(iter(spec["table"])))
        return width, width
    return spec["arity"]


def validate(spec):
    require(type(spec) is dict and type(spec.get("negated")) is bool, "expected negated flag")
    if "table" in spec:
        fields(spec, "negated", "table", *(["where"] if "where" in spec else []))
        t = spec["table"]
        require(type(t) is dict and t and all(type(k) is str for k in t), "expected table")
        width, _ = widths(spec)
        require(
            0 < width <= 18
            and len(t) == 2**width
            and all(len(k) == width and set(k) <= {"0", "1"} for k in t),
            "expected all bit strings of one width (1..18)",
        )
        validate_terms(t.values(), spec.get("where", []))
        if not any(map(parameter, t.values())):
            bind(t.values(), {}, spec.get("where", []))
    else:
        fields(spec, "negated", "op", "arity", "cost")
        require(spec["op"] in ("or", "and"), "unknown gate")
        require(type(spec["arity"]) is list and len(spec["arity"]) == 2, "expected arity interval")
        lo, hi = widths(spec)
        integer(lo)
        if hi is not None:
            integer(hi, lo)
        if spec["cost"] not in (None, "weight"):
            integer(spec["cost"], 1)


def validate_task(task):
    """Validate a declaration independently of the choice of strategy."""
    fields(task, "format", "name", "variable_cost", "functions", *(["ratio"] if "ratio" in task else []))
    require(
        task["format"] == "boolean-task-1" and type(task["name"]) is str and task["name"].strip(),
        "expected a named boolean-task-1",
    )
    charge, functions = task["variable_cost"], task["functions"]
    require(type(charge) is list and len(charge) == 2, "expected two variable costs")
    validate_terms(charge, [])
    require(type(functions) is dict and functions, "expected functions")
    for name, spec in functions.items():
        require(type(name) is str and name.strip(), "empty function name")
        validate(spec)
    if "ratio" in task:
        r = rational(task["ratio"])
        require(_profile(task) == "signed" and 0 <= r <= 100 and r.denominator <= 100, "invalid signed ratio")


def backend(task):
    """Conservative inclusion in the domains of existing profile executors."""
    validate_task(task)
    return _profile(task)


def _profile(task):
    charge, functions = task["variable_cost"], task["functions"]
    gates = [gate(s) for s in functions.values()]
    unary = None if any(map(parameter, charge)) else bind(charge, {})
    result = REFERENCE
    if all(gates):
        if (
            unary == (0, 1)
            and all(g == ("or", None) for g in gates)
            and all(widths(s)[1] is not None and widths(s)[1] <= 3 for s in functions.values())
        ):
            result = "minones"
        if unary == (0, 0) and all(cost is not None for _, cost in gates):
            result = "signed" if any(op == "and" for op, _ in gates) else "weighted"
    return result


def shape(spec, args):
    lo, hi = widths(spec)
    return (
        lo <= len(args)
        and (hi is None or len(args) <= hi)
        and (spec["negated"] or all(x > 0 for x in args))
        and ("table" not in spec or len(set(map(abs, args))) == len(args))
    )


def factor(spec, args, params, reference):
    args = literals(args)
    require(shape(spec, args), "wrong arity, forbidden negation or repeated table argument")
    if "table" in spec:
        # Keys are in argument order, while Factor uses the first argument as bit zero.
        keys = ("".join(bits)[::-1] for bits in product("01", repeat=len(args)))
        costs = bind([spec["table"][key] for key in keys], params, spec.get("where", []))
        if reference:
            return Factor("table", args, costs)
    op, cost = gate(spec)
    if cost == "weight":
        fields(params, "weight")
        cost = integer(params["weight"], 1)
    else:
        fields(params)
    return Factor(op, args, price(cost))


def in_language(task, f):
    require(f.offset == 0, "unexpected constant on input")
    rules = [(spec, *gate(spec)) for spec in task["functions"].values()]

    def accepts(row, spec, op, cost):
        if row.op != op or not shape(spec, row.args):
            return False
        if cost == "weight":
            return row.cost != INF and row.cost.denominator == 1
        return row.cost == price(cost)

    for row in f.factors:
        require(any(accepts(row, *rule) for rule in rules), "factor outside task language")
    if f.profile == "signed":
        maximum = max((c.cost for c in f.factors if c.op == "or"), default=0)
        floor = rational(task.get("ratio", 0)) * maximum
        require(all(c.cost >= floor for c in f.factors if c.op == "and"), "outside reward ratio")


def instance(task, data, *, explicit=False):
    """Expand even recognized gates to their declared tables when auditing."""
    if explicit:
        validate_task(task)
        if "ratio" in task:
            # Validate the cross-factor condition before expanding recognized gates.
            instance(task, data)
        profile = REFERENCE
    else:
        profile = backend(task)
    ref = profile == REFERENCE
    vars_key = ["variables"] if any(map(parameter, task["variable_cost"])) else []
    fields(data, "n", "rows", *vars_key)
    n = integer(data["n"])
    require(type(data["rows"]) is list, "expected rows")
    factors = []
    for row in data["rows"]:
        require(type(row) is list and len(row) in (2, 3), "expected [function, args, parameters?]")
        name, args = row[:2]
        require(name in task["functions"], f"undeclared function {name!r}")
        f = factor(task["functions"][name], args, row[2] if len(row) == 3 else {}, ref)
        require(all(abs(x) <= n for x in f.args), "variable outside 1..n")
        factors.append(f)
    if ref:
        if vars_key:
            require(
                type(data["variables"]) is list and len(data["variables"]) == n,
                "expected one parameter map per variable",
            )
        for i in range(n):
            params = data["variables"][i] if vars_key else {}
            costs = bind(task["variable_cost"], params)
            factors.append(Factor("table", (i + 1,), costs))
        return CostSum(tuple(factors))
    ceiling = sum(c.cost for c in factors) if profile != "minones" else 0
    f = Formula(profile, tuple(factors), ceiling=ceiling)
    in_language(task, f)
    return f


def load(task, path, *, explicit=False):
    text = Path(path).read_text(encoding="utf-8")
    if text.lstrip().startswith("{"):
        data = loads(text)
        if "format" not in data:
            return instance(task, data, explicit=explicit)
    profile = backend(task)
    require(profile != REFERENCE, 'expected JSON with "n" and "rows"')
    f = load_instance(profile, path)
    in_language(task, f)
    if explicit:
        costs = bind(task["variable_cost"], {})
        return CostSum(f.factors + tuple(Factor("table", (x,), costs) for x in sorted(f.variables)))
    return f


def envelope(task, policy):
    return {"format": POLICY, "task": task, "policy": policy}


def baseline(f, k=None):
    if k is not None:
        integer(k)
    cost, ones = f.optimum()
    if cost == INF or (k is not None and cost > k):
        return None
    return {"true": sorted(ones), "cost": encoded(cost)}
