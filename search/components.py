# Adapted from weighted_maxsat_np/minones for the components profile.
from fractions import Fraction as F
from itertools import permutations, product
from math import ceil

DEN = 10**9
TYPES = {
    "pair": (2, ("ab",)),
    "triple": (3, ("abc",)),
    "link": (5, ("ab", "cd", "ace")),
    "wedge": (8, ("ab", "cd", "ef", "acg", "beh")),
    "cycle": (9, ("ab", "cd", "ef", "acg", "beh", "dfi")),
}


def cover(name, q):
    """Solve the covering LP on orbits. Return individual word weights."""
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix

    n, clauses = TYPES[name]
    family = {frozenset(ord(x) - 97 for x in c) for c in clauses}

    # Preserving the occurrence count by clause size speeds up the orbit enumeration.
    def kind(v):
        return sorted(len(c) for c in family if v in c)

    kinds = sorted(set(tuple(kind(i)) for i in range(n)))
    groups = [tuple(i for i in range(n) if tuple(kind(i)) == k) for k in kinds]
    sym = []
    for orders in product(*(permutations(g) for g in groups)):
        d = dict(zip(sum(groups, ()), sum(orders, ())))
        if all(frozenset(d[i] for i in c) in family for c in family):
            sym.append(tuple(d[i] for i in range(n)))
    sym.sort()

    def orbit(row):
        return {tuple(row[i] for i in perm) for perm in sym}

    acts = [
        w
        for w in product((-1, 0, 1), repeat=n)
        if w == min(orbit(w)) and all(any(w[i] != -1 for i in c) for c in family)
    ]
    rhs = []
    where = {}
    for t in product((-1, 1), repeat=n):
        if not all(any(t[i] == 1 for i in c) for c in family):
            continue
        for bits in product((0, 1), repeat=n):
            row = tuple(u * (1 + k) for u, k in zip(t, bits))
            if row in where:
                continue
            block = orbit(row)
            j = len(rhs)
            for x in block:
                where[x] = j
            rhs.append(-float(len(block) / q ** (t.count(1) + sum(bits))))
    I = []
    J = []
    for j, w in enumerate(acts):
        for target in product(*[([1, -1] if v == 0 else [v, 2 * v]) for v in w]):
            if target in where:
                I.append(where[target])
                J.append(j)
    matrix = coo_matrix(([-1.0] * len(I), (I, J)), shape=(len(rhs), len(acts))).tocsc()
    out = linprog(
        [1.0] * len(acts),
        matrix,
        rhs,
        method="highs-ipm",
        options={
            "ipm_optimality_tolerance": 1e-10,
            "primal_feasibility_tolerance": 1e-10,
            "dual_feasibility_tolerance": 1e-10,
        },
    )
    if not out.success:
        raise ArithmeticError(out.message)
    rounded = {}
    for word, price in zip(acts, out.x):
        if price > 1e-12:
            block = orbit(word)
            units = ceil(DEN * price / len(block)) + 2
            for y in block:
                rounded["".join("-*+"[u + 1] for u in y)] = units
    return rounded


def generate():
    q = F("2.30799")
    return {
        "version": 1,
        "den": DEN,
        "q": str(q),
        "mu": str(1 / (q - 1)),
        "weights": {name: cover(name, q) for name in TYPES if name != "triple"},
    }
