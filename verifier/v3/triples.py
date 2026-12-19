"""Inductive prices for normalized q^m A^n3. See search/TRIPLES.md.

At a normalized parent assign each degree-three variable a distinct incident
clause. Of the original slots, let e have no live descendant. An unnamed
triple that disappears either has all its slots among those e, or was
resolved by a binary join with a live descendant. These latter joins use
at most d-e slots of the drop d. Only named variables can be substituted.
All transformations preserve this forest, including the single-use fold.
"""
from collections import Counter
from fractions import Fraction

from synthesis.language import require


def induction(report):
    a = Fraction(report.config["domain"]["discount"])
    b = report.q*a
    require(0 < a < 1 and b > 1, "invalid degree-three potential")
    report.extra["normalization"][-1:-1] = [
        "delete guard of degree at least four",
        "inject triples, eliminate every closed block without an alternating path to a free slot",
        "reserve both majority slots of each triple, remove a closed block covering the third slot",
    ]
    report.extra.update(ray_ratio=str(1/b), triple_measure=dict(
        discount=str(a), initial_upper="q^m", lower_base=str(b),
        rank=["clauses", "literal occurrences"], named="charge all visible degree-three variables once",
        outside="at most one loss per erased slot or surviving binary join",
        exact="every nonempty set of triples touches at least two more slots than variables"))
    return a


def local_price(report, formula, proof, degrees, drops):
    q = report.q
    a = Fraction(report.config["domain"]["discount"])
    b = q*a
    occurrences = Counter(abs(lit) for c in formula.clauses for lit in c.literals)
    visible = sorted(x for x, count in occurrences.items() if count == 3)
    loss = a**-len(visible)

    def snapshots(node):
        if node["kind"] == "call":
            yield node["formula"]["clauses"]
        else:
            for edge in node["alternatives"]:
                yield from snapshots(edge["proof"])

    # At exact drop each explicit triple survives. Unseen triples can
    # disappear only if every one of their original positions disappeared
    # with its tail. A minimal set touching just one extra slot would
    # be removed after reserving its first variable's majority slots.
    initial = {slot for c in formula.clauses for slot, _ in c.tails}
    details = []
    cost = Fraction(0)
    for d, block in zip(drops, snapshots(proof), strict=True):
        used = [t["id"] for c in block for t in c["tails"]]
        require(len(used) == len(set(used)) and initial.issuperset(used), "nonlinear tail ancestry")
        erased = sorted(initial.difference(used))
        require(len(erased) <= d, "erased tail count exceeds drop")
        external = max(0, len(erased)-2)
        degrees_here = Counter(abs(l) for c in block for l in c["literals"])
        kept = sorted(x for x, count in degrees_here.items() if count == 3)
        change = len(kept)-len(visible)-external
        exact = q**-d*a**change
        extra = loss*b**(-d-1)
        cost += max(exact, extra)
        details.append(dict(drop=d, erased=erased, kept=kept, change=change, exact=str(exact), extra=str(extra)))
    info = dict(visible_triples=visible, generic=str(cost), calls=details)
    if (len(occurrences) != 1 or not degrees or proof["kind"] != "branch" or
            any(e["proof"]["kind"] != "call" for e in proof["alternatives"])):
        return cost, info
    x = proof["pivot"]
    opposite = [c for c in formula.clauses if -x in c.literals]
    total = len(formula.clauses)
    if len(opposite) != 1 or opposite[0].tails or drops != [total, 1]:
        return cost, info
    # The minority slot is a unit. If only that slot disappears on
    # the right, no other old triple is lost there. All majority slots
    # are then non-units. On the left at exact drop every neighbour has
    # an outside slot (a guard would otherwise have been deleted, or
    # there are just two majority slots). It must survive with degree
    # >=3. A cap of four forces one distinct new triple per slot, and
    # a cap of three makes this combination impossible.
    cap = max(map(sum, degrees))
    cases = {"extra_on_right": loss*(b**-total+b**-2),
             "right_exact_left_extra": loss*(b**(-total-1)+1/q)}
    if cap > 3:
        gained = total-1 if cap == 4 else 0
        cases["both_exact"] = loss*(a**gained*q**-total+1/q)
    info.update(degree_cap=cap, joint={name: str(price) for name, price in cases.items()})
    return min(cost, max(cases.values())), info


def fixed_interval(report):
    """Prove a strict lower endpoint for this tree's inequalities, if tight.

    A single rational cut separates the two ranges of A. Both witnesses
    are extracted from verified leaves. No optimization log is needed.
    """
    if report.remaining:
        return
    q = report.q-Fraction(1, 10**15)
    if q <= 1 or q**-4+1/q <= 1:
        return
    rising = next((i for i, leaf in enumerate(report.leaves)
                   if leaf.get("degree_cap") == 4 and leaf["drops"] == [4, 1]
                   and not leaf["visible_triples"] and "both_exact" in leaf["joint"]
                   and [x["change"] for x in leaf["calls"]] == [-1, 0]), None)
    if rising is None:
        return
    # In the increasing case both upper bounds entering min are at
    # least q^-4 A^3 + q^-1. Locate a dyadic point strictly above 1.
    left, right = Fraction(0), Fraction(1)
    for _ in range(90):
        mid = (left+right)/2
        if mid**3/q**4 + 1/q > 1:
            right = mid
        else:
            left = mid
    up = right**3/q**4 + 1/q
    for i, leaf in enumerate(report.leaves):
        if "calls" not in leaf or "joint" in leaf:
            continue
        terms = [(c["drop"], c["change"]) for c in leaf["calls"]]
        if any(change > 0 for _, change in terms):
            continue
        down = sum(q**-d*right**h for d, h in terms)
        if down > 1 and up > 1:
            # At any smaller q these costs only increase. For A >= right
            # use the rising leaf, for A <= right use the falling one.
            report.extra["triple_interval"] = dict(
                scope="fixed tree and degree-three upper bounds", lower=str(q), upper=str(report.q),
                discount_cut=str(right), at_or_above=dict(leaf=rising, price=str(up)),
                at_or_below=dict(leaf=i, price=str(down), terms=terms))
            return
