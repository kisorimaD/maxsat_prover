"""Price a residual program under the optional degree-three potential."""
from collections import Counter
from fractions import Fraction

from synthesis.language import require


def summarize(proof, drops):
    def stats(node):
        rows = node["formula"]["clauses"]
        degrees = Counter(abs(x) for c in rows for x in c["literals"])
        return sum(d == 3 for d in degrees.values()), sum(len(c["tails"]) for c in rows)

    def calls(node):
        if node["kind"] == "call":
            yield stats(node)
        else:
            for edge in node["alternatives"]:
                yield from calls(edge["proof"])

    k, opaque = stats(proof)
    changes = []
    for d, (survivors, kept) in zip(drops, calls(proof), strict=True):
        erased = opaque-kept
        losses = max(0, erased-2)
        changes.append((d, survivors-k-losses))
    clauses = proof["formula"]["clauses"]
    p = len(clauses)-1
    unit = (proof["kind"] == "branch" and proof["pivot"] == 1 and drops == [p+1, 1]
            and all(edge["proof"]["kind"] == "call" for edge in proof["alternatives"])
            and sum(c["literals"] == [1] for c in clauses) == p
            and any(c["literals"] == [-1] and not c["tails"] for c in clauses))
    return k, tuple(changes), p if unit else None


def price(q, a, effects, degrees):
    k, changes, p = effects
    b = q*a
    # Extra normalization may erase more triples. If no additional slot
    # disappears, at least the explicit triples of each residual survive.
    cost = sum(max(q**-d*a**h, b**(-d-1)*a**-k) for d, h in changes)
    if p is None or not degrees:
        return cost
    cap = max(x+y for x, y in degrees)
    scenarios = [b**(-p-2)+1/q, b**(-p-1)+b**-2]
    if cap >= 4:
        gain = p if cap == 4 else 0
        scenarios.append(q**(-p-1)*a**gain+1/q)
    return min(cost, max(scenarios)*a**-k)


def propose(report):
    """Fit the exposed monotone constraints and then re-run the whole search.

    The joint degree-four case requires A^3 <= q^3(q-1). At a given q
    take the largest allowed discount on a fine rational grid. For the
    other rows used here every exponent of A is nonpositive. This is a
    proposal only. The new policy must pass independent replay at the new
    point, including all omitted constraints and all global decisions.
    """
    rows = set()
    ceiling = False
    for leaf in report["leaves"]:
        if "joint" in leaf:
            if leaf["degree_cap"] == 4 and leaf["drops"] == [4, 1]:
                ceiling = True
        elif "calls" in leaf:
            terms = tuple(sorted((c["drop"], c["change"]) for c in leaf["calls"]))
            if all(change <= 0 for _, change in terms):
                rows.add(terms)
    require(ceiling and rows, "refit requires both rising and falling degree-three constraints")
    scale, precision = 10**15, 10**24

    def candidate(tick):
        q = Fraction(tick, scale)
        limit = int(q**3*(q-1)*precision**3)
        low, high = 0, precision
        while high-low > 1:
            mid = (low+high)//2
            if mid**3 <= limit:
                low = mid
            else:
                high = mid
        a = Fraction(low, precision)
        if q*a > 1 and all(sum(q**-d*a**h for d, h in row) <= 1 for row in rows):
            return q, a

    lo, hi = scale, int(Fraction(report["q"])*scale)
    point = candidate(hi)
    require(point, "no feasible proposal at this precision")
    while hi-lo > 1:
        tick = (lo+hi)//2
        if trial := candidate(tick):
            point, hi = trial, tick
        else:
            lo = tick
    return dict(target=str(point[0]), discount=str(point[1]), decreasing_rows=len(rows),
                source_tree=report["tree_sha256"], source_config=report["config_sha256"],
                source_q=report["q"], source_discount=report["domain"]["discount"],
                q_grid=scale, discount_grid=precision)
