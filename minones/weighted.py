"""Positive integer variable costs via equality copies (§6)."""

from itertools import product

from .solve import clean, satisfied


def solve_weighted(solver, formula, costs, budget):
    """Return original true variables of total cost <=budget, or None.

    Positive integer costs, missing entries cost 1. Large budgets are handled
    by enumeration on the original variables before creating equality copies.
    """
    formula = clean(formula)
    xs = sorted({abs(x) for c in formula for x in c})
    weights = {x: costs.get(x, 1) for x in xs}
    if any(type(w) is not int or w <= 0 for w in weights.values()):
        raise ValueError("variable costs must be positive integers")
    if type(budget) is not int:
        raise ValueError("expected integer budget")
    if budget < 0:
        return None
    if budget >= len(xs):
        for bits in product([0, 1], repeat=len(xs)):
            selected = {x for x, b in zip(xs, bits) if b}
            if sum(weights[x] for x in selected) <= budget and satisfied(formula, selected):
                return selected
        return None
    copy = max(xs, default=0)
    expanded = list(formula)
    for x, w in weights.items():
        if w > budget:
            expanded.append((-x,))
        else:
            for _ in range(w - 1):
                copy += 1
                expanded.extend([(-x, copy), (x, -copy)])
    ans = solver.solve(expanded, budget)
    return None if ans is None else ans & set(xs)
