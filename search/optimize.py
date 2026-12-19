"""Log-convex separation for a fixed Weighted dispatcher. No reference coefficients."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import prod

from priority.derive import alternatives, exponent, resources
from priority.format import branch_id
from priority.generate import POLICY, auxiliary


@lru_cache(None)
def semantics(executable, policy_bytes):
    # Cache only incidence and powers. New policy bytes invalidate all absence paths.
    import json
    from subprocess import check_output

    from priority.derive import cases
    from priority.generate import dispatch

    tables = {}
    for line in check_output([executable, "priority-effects"]).splitlines():
        r = json.loads(line)
        tables[r["type"], r["slots"]] = r["counts"]
    rows = {}
    for action, _ in dispatch(json.loads(policy_bytes)):
        if action in (
            "tiny",
            "split",
            "guard-delete",
            "one-port",
            "pair-reduce",
            "cover",
            "binary",
            "impossible",
        ):
            continue
        for f in {
            "large": ["large", "large-unit", "large-rare"],
            "cubic-branch": ["cubic-branch", "cubic-unit"],
        }.get(action, [action]):
            for x, y, obs in cases(f):
                sides = []
                for side in range(2):
                    facts = resources(f, x, y, obs, side, tables["widths", 3])
                    effects = {
                        tuple(exponent(f, x, y, dict(obs, extra=i), side, facts, w))
                        for w in alternatives(f, x, y, obs, side, facts, tables)
                        for i in range(2)
                    }
                    # Extra is only relevant for the exceptional mixed six-drop.
                    sides.append(sorted(effects))
                rows[branch_id(f, (x, y), obs)] = sides
    return rows


def auxiliary_logs(inequalities=auxiliary, dimension=6):
    # Recover the exponent of each base by evaluating each monomial at
    # the all-ones vector and doubling a single coordinate.
    from math import log

    def values(x):
        return [v for _, vs in inequalities(x) for v in vs]

    base = values([F(1)] * dimension)
    cols = [values([F(2 if i == j else 1) for i in range(dimension)]) for j in range(dimension)]
    for i, c in enumerate(base):
        if all(col[i] == c for col in cols):
            if c > 1:
                raise ValueError("constant constraint")
            continue
        yield [log(v[i] / c) for v in cols], -log(c)


def separate(rows, aux, rhs, start):
    """Separate the worst feasible forest per call, at any fixed dimension."""
    import numpy as np
    from scipy.optimize import minimize

    x = np.array(start)
    dimension = len(start)
    cuts = {}
    history = []
    for _ in range(32):
        selected = {}
        for name, sides in rows.items():
            terms = tuple(max(side, key=lambda e: sum(a * b for a, b in zip(e, x))) for side in sides)
            selected.setdefault(terms, name)
        old = len(cuts)
        cuts.update(selected)
        if old == len(cuts):
            break
        width = max(map(len, cuts))
        powers = np.array([list(row) + [(0,)*dimension]*(width-len(row)) for row in cuts])
        present = np.array([[i < len(row) for i in range(width)] for row in cuts])

        def prices(z):
            return np.exp(powers @ z) * present

        def cons(z):
            return np.r_[rhs - aux @ z, 1 - prices(z).sum(axis=1)]

        def jac(z):
            return np.vstack((-aux, -(prices(z)[:, :, None] * powers).sum(axis=1)))

        bounds = [(0.01, 1)] + [(-1, -1e-6)] * (dimension-1)
        fit = minimize(
            lambda v: v[0],
            x,
            method="SLSQP",
            bounds=bounds,
            constraints=dict(type="ineq", fun=cons, jac=jac),
            options={"ftol": 1e-13},
        )
        if min(cons(fit.x)) < -1e-8:
            raise ValueError(fit.message)
        x = fit.x
        history.append(dict(cuts=len(cuts), q=float(np.exp(x[0]))))
    else:
        raise ValueError("cut limit")
    return x, history, cuts, bounds, prices


def supporting_point(terms, initial, indices):
    """Refine a square active subsystem and compute an exact log tangent.

    The support may omit coordinates. Its weights cancel the other
    active coefficients and give slope -1 in log q at the lower end.
    All inactive rows must still be checked at the upper end.
    """
    if len(terms) != len(indices) or not indices or indices[0] != 0:
        raise ValueError("nonsquare support or missing q")
    point = list(initial)
    for _ in range(6):
        values, jacobian = tangent(terms, point, indices)
        step = solve(jacobian, [1 - v for v in values])
        for j, s in zip(indices, step):
            point[j] = round(point[j] * (1 + s), 24)
    low = F(int(point[0] * 10**15), 10**15)
    point[0] = low
    values, jacobian = tangent(terms, point, indices)
    weights = solve(list(zip(*jacobian)), [-1] + [0] * (len(indices)-1))
    if min(weights) <= 0 or sum(w * (v-1) for v, w in zip(values, weights)) <= 0:
        raise ValueError("not a separating tangent")
    point[0] += F(1, 10**15)
    return point, low, weights


def fit(executable, policy_bytes=None, *, extra=None):
    """Fit one fixed system, optionally with exact additional frontiers.

    Each extra row is the list of *all* call exponents in one joint
    scenario. Padding has zero coefficient, even for one-call reductions.
    Numerical cuts are private to this invocation.
    """
    import numpy as np
    from scipy.optimize import minimize

    rows = dict(semantics(executable, policy_bytes or POLICY.read_bytes()))
    for name, calls in (extra or {}).items():
        if name in rows or not calls or not all(len(e) == 6 and all(type(x) is int for x in e)
                                                for e in calls):
            raise ValueError("invalid joint constraint")
        rows[name] = [(tuple(e),) for e in calls]
    # Scale the auxiliary coefficients back from natural logs of powers of two.
    aux, rhs = map(np.array, zip(*auxiliary_logs()))
    aux = aux / np.log(2)
    x, history, cuts, bounds, prices = separate(rows, aux, rhs, [0.32] + [-0.02] * 5)
    # Maximize slack on inactive constraints without changing the optimum.
    vals = prices(x).sum(axis=1)
    near = [(k, v) for (k, v), c in zip(cuts.items(), vals) if c > 1 - 1e-7]
    for size in range(1, len(near) + 1):
        for chosen in combinations(near, size):
            terms, names = zip(*chosen)
            idx = [j for j in range(6) if any(e[j] for pair in terms for e in pair)]
            if len(idx) != size or 0 not in idx:
                continue
            try:
                point, low, weights = supporting_point(terms, [F(str(v)) for v in np.exp(x)], idx)
                if float(point[0]) < np.exp(x[0]) - 1e-10:
                    continue
                # Variables outside the dual support can move into the interior.
                fixed = [(np.log(float(point[j])),) * 2 if j in idx else bounds[j] for j in range(6)]

                def slack(z):
                    return np.r_[
                        rhs
                        - aux @ z[:-1]
                        - z[-1] * (abs(aux[:, [j for j in range(6) if j not in idx]]).sum(axis=1) > 0),
                        1
                        - prices(z[:-1]).sum(axis=1)
                        - z[-1] * np.array([k not in terms for k in cuts]),
                    ]

                refined = minimize(
                    lambda v: -v[-1],
                    np.r_[x, 0.0],
                    method="SLSQP",
                    bounds=fixed + [(0, 0.001)],
                    constraints=dict(type="ineq", fun=slack),
                    options={"ftol": 1e-12},
                )
                for j in range(6):
                    if j not in idx:
                        point[j] = F(str(round(np.exp(refined.x[j]), 12)))
                return (
                    point,
                    dict(kind="dual", lower=str(low), weights=dict(zip(names, map(str, weights)))),
                    history,
                )
            except (ArithmeticError, ValueError):
                continue
    raise ValueError("no supporting tangent")


def tangent(terms, point, idx):
    values = []
    J = []
    for row in terms:
        prices = [prod(v**p for v, p in zip(point, e)) for e in row]
        values.append(sum(prices))
        J.append([sum(v * e[i] for e, v in zip(row, prices)) for i in idx])
    return values, J


def solve(M, rhs):
    """Gauss-Jordan for small nonsingular square systems."""
    n = len(rhs)
    rows = [list(map(F, row)) + [F(x)] for row, x in zip(M, rhs)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        if pivot is None:
            raise ArithmeticError("singular")
        rows[j], rows[pivot] = rows[pivot], rows[j]
        b = rows[j][j]
        rows[j] = [x / b for x in rows[j]]
        for i in range(n):
            if i != j:
                w = rows[i][j]
                rows[i] = [x - w * y for x, y in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]
