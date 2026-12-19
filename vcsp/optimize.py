"""Numerical joint proposals and exact lower bounds for a fixed tree.

The numerical step has no role in proof replay. Any grid point or
nonnegative combination returned here must pass an independent check.
"""

from fractions import Fraction
from itertools import combinations
from math import log

from .core import rational, require


def polish(tree, start, feature, project, features, history=None, *, adapt=False):
    """Convex constraints in the logarithms of all active bases."""
    import numpy as np
    from scipy.optimize import minimize

    from .policy import fixed_rows

    extended = len(start) == 4
    branches = {arms for _, arms in fixed_rows(tree, feature, project)}
    sides = {rows: np.asarray(rows, dtype=float)[:, :features] for pair in branches for rows in pair}

    def worst(z):
        chosen = {rows: rows[(m @ z).argmax()] for rows, m in sides.items()}
        return {tuple(sorted((chosen[a], chosen[b]))) for a, b in branches}

    conditions = [[1, 3, 2]]
    constants = [0]
    adaptive = extended and adapt
    if extended:
        conditions = [[1, 2, 2, 0], [0, -1, 0, 2]]
        constants = [0, 0]
        if adaptive:
            # With E=q*A*U, expanding the diagonal through degree p
            # bounds R_p^2 below by E^-(p-2) + sum_{k=p+2}^{2p-1} E^-k.
            # Include these convex constraints in the proposal. The
            # exact phase constructs all prices through saturation.
            powers = [[p - 2, *range(p + 2, 2 * p)] for p in range(3, 17)]
            starts = np.cumsum([0] + list(map(len, powers[:-1])))
            terms = np.asarray([[-k - 2, -k, -k, 0] for row in powers for k in row], dtype=float)[
                :, :features
            ]
        else:
            pricing = tree["pairs"]
            conditions.extend([[1, 1, 1, 0], [1, 0, 0, 0]])
            constants.extend([log(rational(pricing["edge"])), log(rational(pricing["vertices"][-1]))])
    matrix = np.asarray(conditions, dtype=float)[:, :features]
    objective = np.eye(features)[0]

    def feasible(z):
        parts = [1.0 - np.exp(exponents @ z).sum(axis=1), matrix @ z - constants]
        if adaptive:
            parts.append(1.0 - np.add.reduceat(np.exp(terms @ z), starts))
        return np.concatenate(parts)

    def jacobian(z):
        gradients = exponents * np.exp(exponents @ z)[:, :, None]
        parts = [-gradients.sum(axis=1), matrix]
        if adaptive:
            parts.append(-np.add.reduceat(terms * np.exp(terms @ z)[:, None], starts, axis=0))
        return np.vstack(parts)

    # Each pair of worst arms is one member of the full convex
    # system. Add them on demand, redoing the maximization after every
    # refit. This avoids building the Cartesian product of both arms.
    z = np.log(start[:features])
    systems = worst(z)
    steps = 0
    for iteration in range(32):
        exponents = np.asarray(sorted(systems), dtype=float)[:, :, :features]
        run = minimize(
            lambda x: x[0],
            z,
            jac=lambda _: objective,
            method="SLSQP",
            constraints=[dict(type="ineq", fun=feasible, jac=jacobian)],
            bounds=[(log(1.2), log(2))] + [(log(0.8), 0)] * (features - 1),
            options={"ftol": 1e-14, "maxiter": 300},
        )
        z = run.x
        steps += int(run.nit)
        additional = worst(z) - systems
        if not additional:
            break
        systems.update(additional)
    exponents = np.asarray(sorted(systems), dtype=float)[:, :, :features]
    if history is not None:
        history.append(
            dict(
                method="SLSQP",
                systems=len(systems),
                features=features,
                steps=steps,
                rounds=iteration + 1,
                initial=list(map(float, start)),
                proposed=list(map(float, np.exp(run.x))),
                residual=float(min(feasible(run.x))),
            )
        )
    if min(feasible(run.x)) < -1e-8 or run.x[0] > log(start[0]) + 1e-8:
        return start
    return list(map(float, np.exp(run.x))) + [1.0] * (len(start) - features)


def point_of(policy):
    data = policy["point"]
    (feature,) = set(data) - {"m", "degree3", "degree4"}
    names = ["m", "degree3", feature]
    if "degree4" in data:
        names.append("degree4")
    return [rational(data[name]) for name in names]


def witnesses(policy):
    """Address all selected assignments and exposed alternatives."""
    for i, phase in enumerate(policy["tree"]["phases"]):
        for j, node in enumerate(phase["tests"]):
            if "alternatives" in node:
                for k, alt in enumerate(node["alternatives"]):
                    yield [i, j, k], node, alt
            else:
                yield [i, j], node, node


def solve_basis(vectors):
    """Solve sum_i weight_i * vector_i == (-1, 0, ..., 0) exactly."""
    size = len(vectors)
    rows = [[v[i] for v in vectors] + [Fraction(-int(i == 0))] for i in range(size)]
    for i in range(size):
        pivot = next((k for k in range(i, size) if rows[k][i]), None)
        if pivot is None:
            return None
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for k in range(size):
            if k != i:
                rows[k] = [x - rows[k][i] * y for x, y in zip(rows[k], rows[i], strict=True)]
    return [row[-1] for row in rows]


def lower(policy, limit=12):
    """Find a short nonnegative combination of supporting hyperplanes."""
    from .policy import mass

    point = point_of(policy)
    unique = {}
    for address, _, case in witnesses(policy):
        key = tuple(sorted(tuple(v) for v in case["worst"]))
        unique.setdefault(key, address)
    ranked = []
    for exps, loc in unique.items():
        price = [mass(point, row) for row in exps]
        gradient = [sum(w * row[i] for w, row in zip(price, exps, strict=True)) for i in range(len(point))]
        ranked.append((1 - sum(price), loc, gradient))
    best = None
    for slack, loc, gradient in ranked:
        if gradient[0] < 0 and not any(gradient[1:]):
            w = -1 / gradient[0]
            if best is None or slack * w < best[0]:
                best = slack * w, [dict(address=loc, multiplier=str(w))]
    for basis in combinations(sorted(ranked)[:limit], len(point)):
        weights = solve_basis([row[2] for row in basis])
        if weights is None or min(weights) < 0:
            continue
        slack = sum(w * row[0] for w, row in zip(weights, basis, strict=True))
        if best is None or slack < best[0]:
            best = (
                slack,
                [
                    dict(address=item[1], multiplier=str(w))
                    for w, item in zip(weights, basis, strict=True)
                    if w
                ],
            )
        if slack < Fraction(1, 10**11):
            break
    require(
        best is not None and point[0] * (1 - best[0]) > 1,
        "no nontrivial supporting combination in the inspected constraints",
    )
    return dict(format="vcsp-tangents-1", policy=policy, cuts=best[1], lower=str(point[0] * (1 - best[0])))
