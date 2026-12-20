"""Local Boolean table calculus. Coordinates refer to literals, before negation.

A preference is one contribution to a pin: every other incident contribution
(including the variable charge) must agree. A projection closes *all* uses
of the eliminated name. Neither rule assumes anything about external ports.
"""

from collections import Counter
from itertools import product

from .core import INF, price, require, total
from .tasks import parameter, widths

LIBRARY = "vcsp-task-rules-1"
TRANSFER = "vcsp-task-transfer-1"


def actions(spec):
    lo, hi = widths(spec)
    if "table" not in spec:
        yield ["restrict"]
        return
    for axis in range(lo):
        yield ["project", axis]
        for bit in (0, 1):
            yield ["prefer", axis, bit]
    if hi == 2:
        yield ["cut"]


def inequalities(spec, action):
    """Necessary and sufficient pointwise tests, in the declaration's sum syntax."""
    if action[0] == "prefer":
        _, axis, bit = action
        t = spec["table"]
        for bits in product("01", repeat=widths(spec)[0] - 1):
            key = "".join(bits)
            a, b = key[:axis], key[axis:]
            yield [[t[a + str(bit) + b]], "<=", [t[a + str(1 - bit) + b]]]
    elif action[0] == "cut":
        t = spec["table"]
        diag, off = [t["00"], t["11"]], [t["01"], t["10"]]
        yield [diag, "<=", off]
        if spec["negated"]:
            # An odd number of sign flips swaps the two diagonals.
            yield [off, "<=", diag]


def _sum(terms):
    constant = total(price(x) for x in terms if not parameter(x))
    return constant, Counter(x for x in terms if parameter(x))


def _leq(a, b):
    # Extended reals: never cancel a common parameter (it may be infinite).
    return b[0] == INF or (a[0] <= b[0] and a[1] <= b[1])


class Conditions:
    """Sound, deliberately incomplete entailment by monotonicity and transitivity."""

    def __init__(self, where):
        self.edges = []
        for left, op, right in where:
            a, b = _sum(left), _sum(right)
            if op != ">=":
                self.edges.append((a, b))
            if op != "<=":
                self.edges.append((b, a))

    def classify(self, test):
        left, _, right = test
        if left == right:
            return "universal"
        a, b = _sum(left), _sum(right)
        if _leq(a, b):
            return "universal"
        if not b[1] and a[0] > b[0]:
            return "impossible"
        todo = [a]
        seen = set()
        while todo:
            current = todo.pop()
            for i, (x, y) in enumerate(self.edges):
                if i not in seen and _leq(current, x):
                    if _leq(y, b):
                        return "declared"
                    seen.add(i)
                    todo.append(y)
        if len(left) == len(right) == 2:
            # Add two inequalities; unlike cancellation this also works at infinity.
            for order in (right, right[::-1]):
                pair = [self.classify([[x], "<=", [y]]) for x, y in zip(left, order)]
                if all(s in ("universal", "declared") for s in pair):
                    return "declared" if "declared" in pair else "universal"
        return "conditional"


def guard(spec, action):
    """Large slices are identified by their action and task, not duplicated in JSON."""
    conditions = Conditions(spec.get("where", []))
    counts = Counter()
    examples = []
    cache = {}
    for test in inequalities(spec, action):
        key = tuple(test[0]), tuple(test[2])
        if key not in cache:
            if len(cache) >= 1024:
                cache.clear()
            cache[key] = conditions.classify(test)
        scope = cache[key]
        if len(examples) < 16:
            examples.append(test)
        counts[scope] += 1
    scope = next((s for s in ("impossible", "conditional", "declared") if counts[s]), "universal")
    return {
        "scope": scope,
        "counts": dict(counts),
        "conditions": examples,
        "omitted": sum(counts.values()) - len(examples),
    }


def target_rule(source, target, action):
    """Reinstantiate the operation, never copy a premise about the source prices."""
    if widths(source) != widths(target) or ("table" in source) != ("table" in target):
        return {"scope": "incompatible"}
    require(action in actions(target), "unknown target action")
    return guard(target, action)


def eligibility(spec, method):
    """Proof obligations on one input function. Unary charges are unrestricted."""
    _, hi = widths(spec)
    if hi is not None and hi <= 1:
        return {"scope": "unary"}
    if method == "cut":
        if hi != 2 or "table" not in spec:
            return {"open": "requires a binary table or unary factor"}
        proof = guard(spec, ["cut"])
        if proof["scope"] in ("conditional", "impossible"):
            return {"open": "submodularity not proved for every allowed sign and cost", "guard": proof}
        return {"scope": "submodular", "guard": proof}
    if method == "support":
        if hi is None or hi > 18:
            return {"open": "support branching requires bounded width <= 18"}
        if "table" in spec:
            terms = [v for v in spec["table"].values() if v is not None]
            values = {v if parameter(v) else price(v) for v in terms}
            if len(values) > 1:
                return {"open": "different finite costs may survive restriction"}
        elif spec["cost"] is not None:
            return {"open": "soft gate"}
        return {"scope": "constant-on-support", "width": hi}
    require(method == "eliminate", "unknown table strategy")
    return {"scope": "factor", "arity": list(widths(spec))}


def preference_proof(spec, bit):
    """Prove that setting a variable to this bit never increases a row."""
    width, hi = widths(spec)
    if "table" not in spec:
        if hi == 0 or (bit == 1 and not spec["negated"]):
            return {"scope": "universal"}
        return {"open": "a gate may prefer the opposite literal"}
    conditions = Conditions(spec.get("where", []))
    proved = Counter()
    for axis in range(width):
        for value in (0, 1) if spec["negated"] else (bit,):
            action = ["prefer", axis, value]
            for test in inequalities(spec, action):
                scope = conditions.classify(test)
                if scope not in ("universal", "declared"):
                    return {
                        "open": "unproved preference",
                        "action": action,
                        "condition": test,
                        "scope": scope,
                    }
                proved[scope] += 1
    return {"proved": dict(proved)}


def dominance(task):
    """Try both global pins, including variable charges as a separate factor."""
    unary = {"table": dict(zip("01", task["variable_cost"])), "negated": False}
    proofs = []
    for bit in (0, 1):
        charge = preference_proof(unary, bit)
        functions = {k: preference_proof(s, bit) for k, s in task["functions"].items()}
        proofs.append({"bit": bit, "charge": charge, "functions": functions})
        if "open" not in charge and all("open" not in p for p in functions.values()):
            return {"pin": proofs[-1]}
    return {"attempts": {"open": proofs}}
