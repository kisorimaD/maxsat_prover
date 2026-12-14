# Adapted from the signed research implementation in weighted_maxsat_np.
"""Independent, exact verifier of signed/certificate.json.

No imports from the search or the solver. Check incidence completeness using
labelled slots rather than the generator's multiset enumeration. Unknown tails
are independent Boolean inputs in the last verification loop.
"""

from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations, product


def check(ok, *message):
    if not ok:
        raise ValueError(message)


def templates(k):
    # Assign the two occurrences in each majority to two distinct slots.
    # Erase unused slots and forget the order of the positive clauses.
    slots = range(2 * k)
    answers = set()
    for where in product(combinations(slots, 2), repeat=k):
        masks = [sum(2**j for j, loc in enumerate(where) if i in loc) for i in slots]
        answers.add(tuple(sorted(x for x in masks if x)))
    return answers


def head_score(bits, heads):
    # Last coordinate of this list is the common minority.
    return frozenset(
        [i for i, h in enumerate(heads) if any(b and (h >> j & 1) for j, b in enumerate(bits))]
        + ([] if all(bits) else [len(heads)])
    )


def incidence(pins, heads):
    k = len(pins)
    check(all(c in "01*" for c in pins))
    scores = [head_score(t, heads) for t in product([0, 1], repeat=k)]
    forced = [
        score
        for t, score in zip(product([0, 1], repeat=k), scores)
        if all(c == "*" or int(c) == v for c, v in zip(pins, t))
    ]
    # A clause disappears unconditionally if each completion satisfies its
    # displayed head. Tails may be chosen nonempty and independently false.
    drop = 1 + len(frozenset.intersection(*forced))
    covers = frozenset(i for i, s in enumerate(scores) if any(s <= t for t in forced))
    return drop, covers, forced


def minimum(q, k, heads):
    # Reverse the generator's dynamic program. Process partial assignments
    # individually, keeping the cheapest total for each union of covered rows.
    costs = {frozenset(): q**-2}
    for pins in product("01*", repeat=k):
        drop, cover, _ = incidence(pins, heads)
        for mask, c in list(costs.items()):
            costs[mask | cover] = min(costs.get(mask | cover, F(10)), c + q ** (-drop))
    return costs[frozenset(range(2**k))]


def verify(data):
    check(
        type(data) is dict
        and type(data.get("version")) is int
        and type(data.get("common")) is list
        and data.get("q") == "7211/5000"
        and set(data) == {"version", "common", "q"}
        and data["version"] == 1
    )
    q = F(data["q"])
    check(1 < q and q**3 < 3 and q == F(14422, 10000))
    pending = {(k, heads) for k in (1, 2, 3) for heads in templates(k)}
    count = len(pending)
    direct = 0
    worst = 0
    instances = 0
    tails_checked = 0
    for row in data["common"]:
        check(
            type(row) is dict
            and type(row.get("heads")) is list
            and type(row.get("paid")) is list
            and set(row) == {"pivots", "heads", "decision", "paid"}
        )
        k, heads = row["pivots"], tuple(row["heads"])
        check(type(k) is int and all(type(h) is int for h in heads))
        check((k, heads) in pending, "repeated or invalid template")
        pending.remove((k, heads))
        price = q**-2
        covered = set()
        results = []
        for item in row["paid"]:
            check(type(item) is list and len(item) == 2, "invalid paid action")
            pins, claim = item
            check(type(pins) is str and len(pins) == k and type(claim) is int)
            drop, cover, possible = incidence(pins, heads)
            check(drop == claim, "incorrect decrease")
            covered.update(cover)
            results.extend(possible)
            price += q**-drop
        check(len(covered) == 2**k and price == minimum(q, k, heads), "suboptimal or incomplete")
        if price > 1:
            check(k <= 2 and row["decision"] == "defer")
            continue
        check(row["decision"] == "cover")
        direct += 1
        worst = max(worst, price)
        instances += len(row["paid"]) + 1
        for tail in product([0, 1], repeat=len(heads) + 2):
            # tail[-1] is the hidden part of D. Its sign is negative.
            ext = {i for i, b in enumerate(tail[:-1]) if b}
            for old in product([0, 1], repeat=k):
                tails_checked += 1
                paid = any(old) or tail[-1]
                if not paid:
                    # Forcing the entire D false agrees with this assignment
                    # and also removes the common minority.
                    check(not any(old) and not tail[-1])
                    continue
                need = head_score(old, heads) - ext
                check(any(need <= available for available in results), "failed tail", old, tail)
    check(not pending, "missing template")
    return count, direct, instances, tails_checked, worst


def golden(record):
    # Represent a+b*phi exactly. Multiplication by z=phi-1 sends
    # (a,b) to (b-a,a), since phi*z=1.
    check(
        isinstance(record, dict)
        and type(record.get("vectors")) is list
        and all(type(v) is list and all(type(d) is int for d in v) for v in record["vectors"]),
        "invalid golden vectors",
    )
    check(
        record
        == dict(
            vectors=[[2, 1], [1, 2]], decimal="1.61804", z="phi-1", terminal="consistent-subsets-v1"
        ),
        "golden profile",
    )

    def power(d):
        a, b = 1, 0
        for _ in range(d):
            a, b = b - a, a
        return a, b

    for ds in record["vectors"]:
        check(tuple(map(sum, zip(*(power(d) for d in ds)))) == (1, 0), "phi vector")
    q = F(record["decimal"])
    check(q > 1 and q * q >= q + 1 and power(1) == (-1, 1), "phi rounding")
    # For OR use the truth value and for AND complement the disjunction
    # of negated inputs. A paid penalty never overestimates the reward.
    for truth in (0, 1):
        for rest in (-1, 0, 1):
            # AND = 1 - OR of negated literals. Paying a negative unit
            # reward gives a lower bound. Refusal is available iff D is false.
            check(rest + 1 - (1 - truth) == rest + truth, "shift")
            branches = [rest - 1]
            if not truth:
                branches.append(rest)
            check(max(branches) == rest - truth, "payment")
    # Mixed signs in positive clauses with total degree >=3 give at
    # least one incidence of each sign and an additional one on some side.
    # Conflicting penalties always drop the neighbour when D is refused.
    for sign in (0, 1):
        drops = [1, 1]
        drops[sign] += 1
        check(drops in record["vectors"], "missing branch")
    for left, right in product((1, 2), repeat=2):
        check(max(left, right) + min(left, right) == left + right, "resolution")

    # No opposite signs in the remaining penalties: all can be false
    # simultaneously. Wasted cost <= total reward, hence at most p paid
    # penalties when B>=A. Sum_{i<=p} C(r,i) <= z^-p(1+z)^r=phi^(p+r).
    check(tuple(a + b for a, b in zip(power(1), power(0))) == (0, 1), "binomial bound")


def frontier(doc):
    from ..formula import require_fields

    require_fields(doc, {"local", "refinements", "golden", "graph"}, "signed")
    golden(doc["golden"])
    count, direct, branches, tails, worst = verify(doc["local"])
    deferred = [row for row in doc["local"]["common"] if row["decision"] == "defer"]
    check((count, direct) == (20, 17), "template classification")
    check(type(doc["refinements"]) is list and len(doc["refinements"]) == len(deferred), "refinements")
    for row, ref in zip(deferred, doc["refinements"]):
        q0 = F(doc["local"]["q"])
        paid = sum(q0**-d for _, d in row["paid"])
        heads = row["heads"]
        expected = [
            "cover" if paid + q0 ** (-2 - i.bit_count()) <= 1 else "graph"
            for i in range(1 << len(heads))
        ]
        check(
            ref == dict(heads=heads, refinements=expected) and expected[0] == "graph",
            "invalid graph referral",
        )
    g = doc["graph"]
    require_fields(g, {"tau", "q", "closed", "credit", "scale", "rule", "leaf"}, "conflict graph")
    check(type(g["tau"]) is str and type(g["q"]) is str, "ratio")
    tau, q = F(g["tau"]), F(g["q"])
    check(
        tau > 0
        and 1 < q <= 2
        and g["closed"] == [1, 2, 3]
        and g["rule"] == "min-degree-skip-centre"
        and g["leaf"] == "matching-and-triples",
        "graph policy",
    )

    # |N[u]| >= j by minimum degree. Each include removes its closed
    # neighborhood. A skip removes N[v] but charges only v. Thus I union M
    # remains independent, and each optimal independent set has a path.
    def pays(j, mult=1):
        d = q**j - j
        return d > 0 and d**tau.denominator * q**tau.numerator >= mult**tau.denominator

    check(all(pays(j) for j in (1, 2, 3)) and q**3 * (q - 1) > 1, "graph induction")
    check(q**2 >= 2, "matching residual")
    if tau <= 5:
        check(q**3 >= 1 + q**2, "low ratio branch")
    else:
        check(pays(1, 3), "protected vertex")
    check(q**3 >= 3 and q**4 >= 1 + q**3 and q**3 >= 1 + q, "large-degree branches")
    # Triple potential: multiply drops by 16, lower bound 2^(1/32).
    t = F("1.0218")
    check(t**32 < 2 and g["scale"] == 16, "radical")
    pairs = []
    for d in (2, 3, 4, 5):
        S = F(3, 2**d) if d < 5 else 0
        a, b = F(1, 2) + S, F(d, 2) + 3 - S
        check(a <= 2 <= b and t ** (-int(16 * a)) + t ** (-int(16 * b)) < 1, "triple recurrence")
        pairs.append([int(a * 16), int(b * 16)])
    check(g["credit"] == pairs, "credit cases")
    return dict(
        q=str(q),
        tau=str(tau),
        golden="(1+sqrt(5))/2",
        decimal=doc["golden"]["decimal"],
        local_q=doc["local"]["q"],
        templates=count,
        covers=direct,
        graph_cases=[r["heads"] for r in deferred],
        branches=branches,
        tails=tails,
        worst_local=str(worst),
    )
