"""Fit width and optional marked-variable coefficients.

The width split is joint across the two children. An occurrence in a
ternary becomes short on the falsifying side. A wider occurrence pays
an additional surviving neighbour on the satisfying side.
"""
from fractions import Fraction
from itertools import combinations
from math import ceil

from priority.derive import bound, mass
from priority.generate import POLICY, auxiliary, fraction
from search.optimize import auxiliary_logs, semantics, separate, supporting_point
from synthesis.language import require
from . import marked as marks

COORDINATES = "qABCUVD"


def shifts(row):
    """Enumerate (ternaries, lost long clauses, additional live neighbours)."""
    family, obs = row["family"], row["observations"]
    if family in ("five-singleton", "singleton-branch") and row["drops"] == [5, 1]:
        count = (4 if family == "five-singleton" else 3)-obs["binary"]
        for ternaries in range(count+1):
            yield ternaries, [count, ternaries], count-ternaries
        return
    removed = [0, 0]
    if family == "regular-22" and row["drops"] == [2, 2]:
        removed = [2-k for k in obs["binary"]]
    if family == "singleton-branch" and row["drops"] == [6, 1] and not obs["binary"]:
        # For (6,1) this is a presence flag. Its positive value does not
        # specify how many of the three positions are binary.
        removed[0] = 3
    yield None, removed, 0


def variants(row, incidence, marked=False, tables=None):
    if marked:
        split = marks.partitions(row, tables)
        if split is not None:
            yield from split
            return
    family, drops = row["family"], row["drops"]
    if incidence and family == "singleton-branch" and drops == [6, 1]:
        triples = row["observations"]["triples"]
        # Every binary touches a distinct disappearing triple. Count
        # positive slots of width 2, 3 and >=4 in the same parent.
        for binary in (range(1, triples+1) if row["observations"]["binary"] else [0]):
            wide = 3-binary
            for ternary in range(wide+1):
                neighbours = binary+2*ternary+3*(wide-ternary)
                lost = 2*triples+3*(2-triples)
                yield dict(ternaries=ternary, binary=binary, long_removed=[wide, ternary],
                           survivors=max(1, neighbours-lost))
        return
    if incidence and drops == [4, 3]:
        if family == "cubic-unit":
            return
        if family == "cubic-branch":
            yield dict(rare_width=2, long_removed=[0, 0])
            yield dict(rare_width=3, long_removed=[1, 1])
            return
    for t, removed, gain in shifts(row):
        yield dict(ternaries=t, long_removed=removed, extra=gain)


def label(key, variant):
    if "part" in variant:
        return key+"/"+variant["part"]
    if "rare_width" in variant:
        return key+"/rare="+str(variant["rare_width"])
    if "binary" in variant:
        key += "/count="+str(variant["binary"])
    t = variant["ternaries"]
    return key if t is None else key+"/ternary="+str(t)


def extend(row, powers, side, variant, marked=False):
    if "part" in variant:
        return marks.expand(row, powers, side, variant)
    p = list(powers)
    if "survivors" in variant:
        k = variant["binary"]
        if side:
            p[4] = k
        elif k or variant["ternaries"] != 3:
            # At most 2-i fours and i triples vanish besides the pivot.
            # For three ternaries the original compensated unit estimate
            # covers both possible survivor counts more tightly.
            i = row["observations"]["triples"]
            n = variant["survivors"]
            p = [-6, n-i, i-3-n, 0, -2+int(k > 0 and i == 2), 0]
    elif "rare_width" in variant:
        if side == 0 and variant["rare_width"] == 2:
            p[4] += 1
    elif side == 0:
        extra = variant["extra"]
        if row["family"] == "five-singleton":
            p[2] += extra
        else:
            p[1] += extra
            p[2] -= extra
    # short = m - long. Each immediate long deletion or ternary
    # shortening improves the generic bound delta(short) >= -drop.
    p.append(variant["long_removed"][side]+p[0])
    if marked:
        p.append(-marks.lost(row, marks.selection()["order"]))
    return tuple(p)


def system(executable, control, extra, incidence=False, marked=False):
    tables = {(r["type"], r["slots"]): r["counts"] for r in control if r["kind"] == "supports"}
    base = semantics(executable, POLICY.read_bytes())
    rows = {}
    for item in control:
        if item["kind"] != "branch":
            continue
        key = item["id"]
        for variant in variants(item, incidence, marked, tables):
            name = label(key, variant)
            rows[name] = [tuple(extend(item, powers, side, variant, marked) for powers in choices)
                          for side, choices in enumerate(base[key])]
    for name, calls in extra.items():
        require(name not in rows and calls and all(len(e) == 7+int(marked) for e in calls), "wrong short-clause scenario")
        rows[name] = [(tuple(e),) for e in calls]
    return rows


def prove(control, point, incidence=False, marked=False):
    """Generate fresh witnesses at the fitted bases for every forest and ray."""
    tables = {(r["type"], r["slots"]): r["counts"] for r in control if r["kind"] == "supports"}
    # A private replacement touches at most four old slots before cleanup.
    # This conservative substitution also suffices for terminal inequalities.
    aux = [point[0]*point[-1]**(2 if incidence else 4), *point[1:6]]
    induction = {}
    for name, checks in (marks.induction(point) if marked else auxiliary(aux)):
        require(max(checks) <= 1, f"rounded short measure failed induction {name}")
        induction[name] = list(map(fraction, checks))
    branches = []
    prices = {}
    for row in control:
        if row["kind"] != "branch":
            continue
        effects = [bound(row["family"], *row["drops"], row["observations"], side, tables, point[:6])[0]
                   for side in range(2)]
        scenarios = []
        for variant in variants(row, incidence, marked, tables):
            powers = [extend(row, effect["powers"], i, variant, marked) for i, effect in enumerate(effects)]
            value = sum(mass(tuple(point), p) for p in powers)
            name = label(row["id"], variant)
            require(value <= 1, f"rounded short measure failed row {name}")
            prices[name] = value
            visible = {k: v for k, v in variant.items() if k not in ("adjustments", "erased")}
            scenarios.append(dict(visible, powers=powers, price=fraction(value)))
        entry = dict(id=row["id"], effects=effects, scenarios=scenarios)
        if not scenarios:
            require(incidence and row["family"] == "cubic-unit" and row["drops"] == [4, 3],
                    "unexpected empty width partition")
            entry["exclusion"] = dict(capacity=[2, 1], demands=[
                [a, b, a+int(b == 1), b+int(a == 1)] for a in (1, 2) for b in (1, 2)])
        branches.append(entry)
    proof = dict(kind="short-clauses", bases=dict(zip(COORDINATES+"E", map(fraction, point))),
                 induction=induction, branches=branches)
    if marked:
        proof["selection"] = marks.selection()
    return proof, prices


def polish_free(point, locked, cuts):
    """Recover slack lost to rounding in coordinates outside the support.

    Project the worst almost-tight cut along its free logarithmic
    gradient. The supporting tangent has zero exponents on these axes.
    This is only a proposal. All forests and auxiliary inequalities are
    checked exactly again before it can become a certificate.
    """
    free = sorted(set(range(len(point)))-set(locked))
    rows = [terms for terms in cuts if any(p[i] for p in terms for i in free)]
    if not rows:
        return point
    margin = Fraction(1, 10**10)
    point = list(point)
    for _ in range(2*len(point)):
        x = tuple(point)
        value, terms = max((sum(mass(x, p) for p in row), row) for row in rows)
        if value < 1-margin:
            break
        gradient = {i: sum(p[i]*mass(x, p) for p in terms) for i in free}
        norm = sum(g*g for g in gradient.values())
        if not norm:
            break
        for i, g in gradient.items():
            point[i] = round(x[i]*(1-(value-1+2*margin)*g/norm), 16)
    return point


def refine(control, initial, cuts, values, extra, incidence=False, marked=False):
    """Use only the fallback envelope for an optional new lower bound.

    Guarded programs can change or disappear. They can constrain the
    fitted point but cannot support this particular lower certificate.
    """
    near = [(terms, name) for (terms, name), v in zip(cuts.items(), values)
            if name not in extra and v > 1-1e-8]
    for size in range(1, min(len(near), len(initial))+1):
        for chosen in combinations(near, size):
            terms, names = zip(*chosen)
            idx = [j for j in range(len(initial)) if any(e[j] for row in terms for e in row)]
            if len(idx) != size or 0 not in idx:
                continue
            try:
                point, lower, weights = supporting_point(terms, initial, idx)
                if marked:
                    point = polish_free(point, idx, cuts)
                if point[0] > initial[0] or not all(0 < v < 1 for v in point[1:]):
                    continue
                proof, prices = prove(control, point, incidence, marked)
                actual = {label(b["id"], s): tuple(s["powers"])
                          for b in proof["branches"] for s in b["scenarios"]}
                if any(actual[name] != term for name, term in zip(names, terms)):
                    continue
                if any(sum(mass(tuple(point), tuple(p)) for p in calls) > 1 for calls in extra.values()):
                    continue
                proof["support"] = dict(kind="short-tangent", lower=fraction(lower),
                                        weights=dict(zip(names, map(fraction, weights))))
                return point, proof, prices
            except (ArithmeticError, ValueError):
                continue
    proof, prices = prove(control, initial, incidence, marked)
    return initial, proof, prices


def fit_short(executable, control, initial, extra=None, *, incidence=False, marked=False):
    """Separate forests in log space, round upwards in q and certify in Q."""
    import numpy as np

    rows = system(executable, control, extra or {}, incidence, marked)
    constraints = auxiliary_logs(marks.induction, 8) if marked else auxiliary_logs()
    aux, rhs = map(np.array, zip(*constraints))
    aux /= np.log(2)
    if not marked:
        aux = np.column_stack([aux, (2 if incidence else 4)*aux[:, 0]])
    start = [float(x) for x in initial]
    while len(start) < 7+int(marked):
        start.append(1-1e-5)
    x, history, cuts, _, evaluate = separate(rows, aux, rhs, np.log(start))
    values = np.exp(x)
    point = [Fraction(ceil(float(values[0])*10**9)+1, 10**9),
             *(Fraction(str(round(float(v), 12))) for v in values[1:])]
    point, proof, prices = refine(control, point, cuts, evaluate(x).sum(axis=1), extra or {}, incidence, marked)
    for name, calls in (extra or {}).items():
        require(sum(mass(tuple(point), tuple(p)) for p in calls) <= 1, f"unpaid short extension {name}")
    history.append(dict(rational=list(map(str, point)), joint_rows=len(prices),
                        binding=max(prices, key=prices.get), guards=len(extra or {})))
    if "support" in proof:
        history[-1].update(lower=str(Fraction(*proof["support"]["lower"])),
                           support=sorted(proof["support"]["weights"]))
    return point, proof, prices, history
