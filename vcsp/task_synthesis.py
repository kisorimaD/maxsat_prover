"""Search over finite, profile-independent Boolean strategies."""

from fractions import Fraction

from .core import encoded, require
from .task_rules import LIBRARY, TRANSFER, actions, guard, target_rule
from .tasks import envelope, validate_task, widths


def library(task):
    validate_task(task)
    entries = [
        {"function": name, "action": a, "guard": guard(spec, a)}
        for name, spec in sorted(task["functions"].items())
        for a in actions(spec)
    ]
    return {"format": LIBRARY, "task": task, "entries": entries}


def transfer(source, task):
    from verifier.vcsp.task_rules import replay

    replay(source)
    validate_task(task)
    results = []
    for i, entry in enumerate(source["entries"]):
        spec = source["task"]["functions"][entry["function"]]
        for name, target in sorted(task["functions"].items()):
            results.append(
                {"entry": i, "function": name, "guard": target_rule(spec, target, entry["action"])}
            )
    return {"format": TRANSFER, "source": source, "task": task, "results": results}


def base(drops):
    """Smallest multiple of 10^-6 paying for the worst branch."""
    lo, hi = 10**6, 2 * 10**6
    while lo < hi:
        mid = (lo + hi) // 2
        q = Fraction(mid, 10**6)
        if sum(q**-d for d in drops) <= 1:
            hi = mid
        else:
            lo = mid + 1
    return encoded(Fraction(hi, 10**6))


def candidate(task, method):
    from .task_rules import dominance, eligibility

    if method == "dominance":
        domain = dominance(task)
    else:
        domain = {k: eligibility(s, method) for k, s in task["functions"].items()}
    proof = {"format": "vcsp-table-policy-1", "method": method, "domain": domain}
    if any("open" in result for result in domain.values()):
        return dict(proof, coverage=None)
    bounds = [widths(s)[1] for s in task["functions"].values()]
    if method == "dominance":
        coverage = {"parameter": "polynomial", "q": 1, "cases": ["pin-all", domain["pin"]["bit"]]}
    elif method == "cut":
        coverage = {"parameter": "polynomial", "q": 1, "cases": ["unary", "submodular-pair", "min-cut"]}
    elif method == "support":
        width = max([1] + bounds)
        drops = list(range(1, width + 1))
        coverage = {
            "parameter": "n",
            "q": base(drops),
            "cases": [
                {"no-forbidden-row": "unary-minimum"},
                {"forbidden-row": "first-difference", "drops": drops},
            ],
        }
    else:
        degree = 3 if all(w is not None and w <= 2 for w in bounds) else 2
        drops = [degree, degree]
        coverage = {
            "parameter": "sum(max(arity-1,0))",
            "q": base(drops),
            "cases": [
                {"ports-at-most": 2, "action": "project", "rank-drop": 1},
                {"max-degree-at-most": 1, "action": "disjoint"},
                {"action": "pin", "values": [0, 1], "drops": drops},
            ],
        }
    coverage["partition"] = "connected-components"
    return dict(proof, coverage=coverage)


def synthesize(task, method="auto"):
    validate_task(task)
    methods = ["cut", "dominance", "support", "eliminate"]
    if method != "auto":
        require(method in methods, "unknown table method")
        methods = [method]
    for choice in methods:
        proof = candidate(task, choice)
        if proof["coverage"] is not None:
            break
    return envelope(task, proof)
