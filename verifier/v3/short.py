"""Re-derive Priority bounds with a discount D per clause of width at most two.

This module consumes a verified v2 control as an enumeration of physical
cases only. Even the maximizing forest must be proved again at the new
coefficients. The v2 tangent and old costs have no role in the new bound.
"""
from itertools import product

from synthesis.language import encode, fields, require
from verifier.v2 import pair, rational
from verifier.v2.weighted_dispatch import auxiliary, effect, price


def width_cases(row):
    """Return all joint lower bounds on the decreases of wide clauses.

    A fourth literal is the bottom of an infinite width ray. Every
    further literal pays another B (high) or A/B (low) and the clause
    still stays wide when shortened. The induction checks include both
    ratios. The two sides share the *same* widths.
    """
    family = row["family"]
    obs = row["observations"]
    left, right = row["drops"]
    if (left, right) == (5, 1) and family in {"singleton-branch", "five-singleton"}:
        high = family == "five-singleton"
        positive = 4 if high else 3
        k = obs["binary"]
        # The singleton lemma supplies exactly one occurrence of the lost
        # triple in the three positive slots. All other neighbours survive.
        lost = 0 if high else 1
        moves = row["effects"][0]["facts"]["moves"]
        bounds = set()
        for widths in product((2, 3, 4), repeat=positive):
            if widths.count(2) != k:
                continue
            live = sum(n-1 for n in widths)-lost
            require(live >= moves, "unsupported surviving neighbour count")
            gone = sum(n > 2 for n in widths)
            shortened = sum(n > 2 and n-1 <= 2 for n in widths)
            bounds.add((widths.count(3), gone, shortened, live-moves))
        require(bounds, "no compatible width pattern")
        yield from sorted(bounds)
        return
    if family == "regular-22" and (left, right) == (2, 2):
        # A unit on the pivot would also disappear on its falsifying
        # side, contradicting the two exact drops.
        i, j = obs["binary"]
        yield None, 2-i, 2-j, 0
    elif (family, left, right, obs.get("binary")) == ("singleton-branch", 6, 1, 0):
        # Zero excludes *all* binary positions. The other value is only
        # a Boolean flag in this part of the v2 partition.
        yield None, 3, 0, 0
    else:
        yield None, 0, 0, 0


def supporting_interval(witness, point, rows):
    """Check a supporting plane for this fixed width envelope.

    The logarithms are formal variables. The value of each exponential
    and all components of its logarithmic gradient are rational at
    the proposed point. Convexity turns positive gap and slope -e_q into
    a strict contradiction for every q at or below the proposed endpoint.
    """
    fields(witness, ["kind", "lower", "weights"])
    multipliers = witness["weights"]
    require(witness["kind"] == "short-tangent" and type(multipliers) is dict and multipliers
            and multipliers.keys() <= rows.keys(), "wrong short support")
    lower = rational(witness["lower"])
    require(1 < lower < point[0], "invalid short interval")
    at = (lower, *point[1:])
    gap = 0
    slope = [0]*len(point)
    for name, pair_value in multipliers.items():
        coefficient = rational(pair_value)
        require(coefficient > 0, "nonpositive short multiplier")
        gap -= coefficient
        for powers in rows[name]:
            term = coefficient * price(at, tuple(powers))
            gap += term
            for i, exponent in enumerate(powers):
                slope[i] += term*exponent
    require(gap > 0 and slope == [-1]+[0]*(len(point)-1), "invalid short tangent")
    return dict(scope="fixed short-clause envelope only", lower=str(lower), upper=str(point[0]),
                support=sorted(multipliers), gap=str(gap))


def replay(proof, control, *, incidence=False, marked=False, supporting_rows=None):
    fields(proof, ["kind", "bases", "induction", "branches"]+(["selection"] if marked else []), ["support"])
    require(proof["kind"] == "short-clauses", "missing width argument")
    require(not marked or incidence, "marks require incidence")
    keys = "qABCUVDE" if marked else "qABCUVD"
    fields(proof["bases"], list(keys))
    point = tuple(rational(proof["bases"][key]) for key in keys)
    q, a, b, _, _, _, discount = point[:7]
    require(q > 1 and all(0 < x < 1 for x in point[1:]), "invalid short-clause coefficients")
    require(a < b and b < 1, "wrong width ray")

    # A long clause has at least three literals. Deletions and restrictions
    # cannot create one. A resolution on two short positions leaves at
    # most one literal from each. Any other merge consumes >= 1 long
    # position if it produces one. Hence delta(short) >= -d throughout
    # assignment + cleanup, and a guard deletion with d=0 never hurts.
    # A private replacement touches <=4 slots before cleanup. For d>=1
    # it can lose at most 4+(d-1) <= 4*d short clauses. For components
    # and terminals the trivial bound short <= m is sufficient. Using
    # q*D^4 in *all* auxiliary inequalities is conservative in each case.
    # Under the refined width argument at most one position can
    # become long. Only the single joined tail may grow. Each other
    # output replaces an internal literal by one selector. The port
    # table produces at most one unit. Thus s'-s >= -d-1 >= -2d.
    reduced = (q*discount**(2 if incidence else 4), *point[1:6])
    require(reduced[0] > 1, "nonprogressing private bound")
    expected = {}
    if marked:
        from . import marked as marks
        marks.selection(proof["selection"])
        conditions = marks.induction(point)
    else:
        conditions = auxiliary(reduced)
    for name, tests in conditions:
        require(all(v <= 1 for v in tests), f"failed auxiliary inequality {name}")
        expected[name] = list(map(pair, tests))
    require(encode(proof["induction"]) == encode(expected), "wrong short induction checks")

    original = [row for row in control if row["kind"] == "branch"]
    require(type(proof["branches"]) is list and len(proof["branches"]) == len(original),
            "missing or extra short branch")
    costs, rows = {}, {}
    for case, row in zip(proof["branches"], original):
        excluded = incidence and row["family"] == "cubic-unit" and row["drops"] == [4, 3]
        fields(case, ["id", "effects", "scenarios"]+(["exclusion"] if excluded else []))
        require(case["id"] == row["id"] and len(case["effects"]) == 2, "wrong short branch")
        for side, witness in enumerate(case["effects"]):
            effect(witness, row["family"], *row["drops"], row["observations"], side, point[:6])
        trials = marks.partition(row, case) if marked else None
        if trials is None and incidence:
            from .incidence import partition
            trials = partition(row, case)
        ordinary = width_cases(row) if trials is None else ()
        if trials is None:
            trials = []
        for t, left, right, extra in ordinary:
            powers = []
            for side, decrease in enumerate((left, right)):
                vector = case["effects"][side]["powers"].copy()
                if not side and extra:
                    if row["family"] == "five-singleton":
                        vector[2] += extra
                    else:
                        vector[1] += extra
                        vector[2] -= extra
                # s' - s = (m' - m) + (long - long').
                vector.append(decrease-row["drops"][side])
                powers.append(vector)
            name = row["id"] if t is None else row["id"]+"/ternary="+str(t)
            trials.append((name, dict(ternaries=t, long_removed=[left, right], extra=extra, powers=powers)))
        require(bool(trials) != excluded, "unjustified empty partition")
        witnesses = []
        for name, trial in trials:
            powers = trial["powers"]
            if marked and "part" not in trial:
                for p in powers:
                    p.append(marks.old_marks(row))
            require(all(len(p) == len(point) for p in powers), "wrong width dimension")
            joint = sum(price(point, tuple(p)) for p in powers)
            require(joint <= 1, f"unpaid short-clause case {name}")
            require(name not in costs, "duplicate joint width case")
            costs[name] = joint
            rows[name] = powers
            witnesses.append(dict(trial, price=pair(joint)))
        require(encode(case["scenarios"]) == encode(witnesses), "wrong or missing joint width case")
    interval = supporting_interval(proof["support"], point, rows) if "support" in proof else None
    if interval and supporting_rows is not None:
        supporting_rows.update({name: rows[name] for name in interval["support"]})
    if incidence and interval:
        interval["scope"] = "fixed marked envelope only" if marked else "fixed incidence envelope only"
    return point, costs, interval
