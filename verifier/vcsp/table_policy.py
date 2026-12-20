"""Finite case proofs for the table interpreter. No solver or search imports."""

from vcsp.core import fields, integer, rational, require
from vcsp.task_rules import dominance, eligibility
from vcsp.tasks import widths

from .task_rules import same


def check_mass(q, drops):
    q = rational(q)
    require(1 <= q < 2, "expected a sub-two base")
    require(sum(q ** -integer(d, 1) for d in drops) <= 1, "branch exceeds parent mass")


def check_elimination(cases, bounds, q):
    # A projection consumes every incident factor. A new factor on <=2
    # ports costs at most one unit. With two ports at least one unit
    # was consumed. Even on a tie, the number of free names drops by one.
    require(type(cases) is list and len(cases) == 3, "missing elimination case")
    project, terminal, split = cases
    same(project, {"ports-at-most": 2, "action": "project", "rank-drop": 1}, "invalid projection")
    same(terminal, {"max-degree-at-most": 1, "action": "disjoint"}, "missing disjoint terminal")
    # Otherwise some name occurs in >=2 nonunary factors. In a binary
    # language every remaining name has >=3 distinct neighbours. Pinning
    # deletes >=1 unit per incident factor, even if a gate collapses.
    minimum = 2 if any(w is None or w > 2 for w in bounds) else 3
    fields(split, "action", "values", "drops")
    same(split["values"], [0, 1], "incomplete Boolean split")
    require(
        split["action"] == "pin" and type(split["drops"]) is list and len(split["drops"]) == 2,
        "missing pin effect",
    )
    for d in split["drops"]:
        integer(d, 1, minimum)
    check_mass(q, split["drops"])


def check_support(cases, bounds, q):
    # Restriction preserves constant finite price. Once no forbidden row
    # remains only unary choices vary. Otherwise every feasible assignment
    # differs first at exactly one position of a forbidden row. Shorter
    # residuals use prefixes of the same (positive) mass sum.
    require(type(cases) is list and len(cases) == 2, "missing support case")
    terminal, split = cases
    same(terminal, {"no-forbidden-row": "unary-minimum"}, "missing unary terminal")
    width = max([1] + bounds)
    same(
        split,
        {"forbidden-row": "first-difference", "drops": list(range(1, width + 1))},
        "missing first-difference arm or wrong progress",
    )
    check_mass(q, split["drops"])


def replay(task, policy):
    fields(policy, "format", "method", "domain", "coverage")
    require(policy["format"] == "vcsp-table-policy-1", "unknown table policy")
    method = policy["method"]
    require(method in ("cut", "dominance", "support", "eliminate"), "unknown table method")
    if method == "dominance":
        domain = dominance(task)
    else:
        domain = {k: eligibility(s, method) for k, s in task["functions"].items()}
    same(policy["domain"], domain, "incomplete function coverage or wrong premises")
    missing = {k: v for k, v in domain.items() if "open" in v}
    proof = policy["coverage"]
    report = {"backend": method, "task": task["name"], "assumptions": []}
    if missing:
        require(proof is None, "bound claimed with uncovered inputs")
        return dict(report, status="incomplete", open=missing)
    fields(proof, "parameter", "q", "cases", "partition")
    # Disjoint variable sets have independent optima. Every component
    # has measure <= the root and there are at most n components.
    require(proof["partition"] == "connected-components", "unproved decomposition")
    cases, q = proof["cases"], proof["q"]
    bounds = [widths(s)[1] for s in task["functions"].values()]
    if method == "dominance":
        # Set each occurrence to the common preferred bit in turn.
        # This includes the charge and each allowed sign independently.
        parameter = "polynomial"
        same(cases, ["pin-all", domain["pin"]["bit"]], "unproved global pin")
        integer(q, 1, 1)
    elif method == "cut":
        parameter = "polynomial"
        same(cases, ["unary", "submodular-pair", "min-cut"], "missing cut case")
        integer(q, 1, 1)
    elif method == "support":
        parameter = "n"
        check_support(cases, bounds, q)
    else:
        parameter = "sum(max(arity-1,0))"
        check_elimination(cases, bounds, q)
    require(proof["parameter"] == parameter, "wrong complexity parameter")
    return dict(report, status="verified", scope="all-inputs", parameter=parameter, q=str(q))
