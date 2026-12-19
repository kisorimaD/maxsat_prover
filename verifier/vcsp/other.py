"""Replay hard-clause observations or a signed gate policy."""

from itertools import combinations, product

from vcsp.core import fields, integer, rational, require

from .local import verify


def hard_domain(mode):
    domain = {((1,),), ((1, 2),), ((1, 2, 3),)}
    if mode == "positive":
        return domain
    require(mode in ("violated", "conflicts"), "unknown hard observation")
    domain.remove(((1, 2, 3),))
    domain.update([((1, 2, 3), (1, 4, 5)), ((1, 2, 3), (1, 2, 4))])
    # One representative per disjoint triple is a lower-bound
    # solution unless it falsifies a clause. Negative literals of that
    # clause point to distinct triples. Its other literals may coincide
    # with nonrepresentatives or require fresh roles.
    blocks = ((1, 2, 3), (4, 5, 6), (7, 8, 9))
    for k in (1, 2, 3):
        forbidden = (-1, -4, -7)[:k]
        for width in range(k, 4):
            names = [x for x in range(1, 3 * k + 3) if -x not in forbidden]
            for more in combinations(names, width - k):
                fresh = [x for x in more if x > 3 * k]
                if fresh and max(fresh) > 3 * k + len(fresh):
                    continue
                domain.add(blocks[:k] + (forbidden + more,))
    return domain


def change(rows, arm):
    """Check that the signed cube denotes an executable trial change.

    A trial chooses one representative in every disjoint positive triple.
    Drop one representative, replace it in that triple and optionally
    lock current representatives of other triples in the witness.
    """
    on = {x for x in arm if x > 0}
    off = {-x for x in arm if x < 0}
    if not off:
        return False
    require(len(off) == 1 and min(rows[-1]) < 0, "invalid negative pin")
    (x,) = off
    blocks = rows[:-1]
    require(-x in rows[-1], "the dropped representative must repair the violation")
    block = next(b for b in blocks if x in b)
    require(
        len(on.intersection(block)) == 1 and (on - set(block)).issubset({b[0] for b in blocks}),
        "invalid change of representatives",
    )
    return True


def composed(doc, q, costs, report):
    depth, credit = doc["depth"], rational(doc["credit"])
    require(0 < credit <= 1, "invalid continuation credit")
    if depth is not None:
        integer(depth, 1, 6)
    # Once any pin changes a trial, the first violated clause stays
    # satisfied. Unless the violation count improves, some new violation
    # involves a fixed literal. Deleting those literals leaves width <=2.
    short = [arms for rows, arms in costs.items() if len(rows[-1]) <= 2]

    def price(arms, c):
        return sum(weight * (c if again else 1) for weight, again in arms)

    if depth is None:
        require(all(price(arms, credit) <= credit for arms in short), "continuation over budget")
    else:
        future = 1
        for _ in range(depth - 1):
            future = max(price(arms, future) for arms in short)
        require(future <= credit, "insufficient finite-depth credit")
    # Trial scans use only the change edges. Every change locks >=1
    # fresh block, so they cost O*(q^b), with b <= remaining budget.
    exploration = max(sum(cost for cost, again in arms if again) for arms in short)
    require(depth is not None or exploration <= 1, "unpaid trial search")
    report.update(depth=depth, credit=str(credit), trial_factor=str(exploration))
    return max(price(arms, credit) for arms in costs.values())


def verify_hard(doc):
    chain = doc["observations"] == "conflicts"
    fields(
        doc, "format", "profile", "point", "cases", "observations", *(["depth", "credit"] if chain else [])
    )
    fields(doc["point"], "k")
    q = rational(doc["point"]["k"])
    remaining = hard_domain(doc["observations"])
    require(q > 1 and len(doc["cases"]) == len(remaining), "missing configuration")
    costs = {}
    for rule in doc["cases"]:
        verify(rule)
        p = rule["pattern"]
        rows = tuple(tuple(body) for _, body, _ in p["rows"])
        require(
            p["profile"] == "minones" and not p["private"] and not p["tails"] and rows in remaining,
            "unknown hard configuration",
        )
        remaining.remove(rows)
        costs[rows] = []
        for act in rule["actions"]:
            pins = act["pin"]
            paid = sum(x > 0 for x in pins)
            require(
                paid and act["keep"] == list(range(len(rows))) and not act["emit"],
                "nonprogressing budget cover",
            )
            require(chain or min(pins) > 0, "unexpected negative pin")
            costs[rows].append((q**-paid, change(rows, pins)))
    report = dict(parameter="k", q=str(q), classes=len(costs), assumptions=[])
    if chain:
        worst = composed(doc, q, costs, report)
    else:
        worst = max(sum(weight for weight, _ in arms) for arms in costs.values())
    require(not remaining and worst <= 1, "budget exceeded or missing configuration")
    return dict(maximum=str(worst), **report)


def verify_signed(doc):
    from .signed import enough, replay, threshold

    if "residual" in doc:
        return replay(doc)
    fields(doc, "format", "profile", "point", "cases", "ratio", "conflict", "pair")
    fields(doc["point"], "m")
    q, r = rational(doc["point"]["m"]), threshold(doc["ratio"])
    require(q > 1 and enough(q, r, q - 1), "subset terminal exceeds base")
    costs = [1 / q]
    left = set(product(("or", "and"), (-1, 1)))
    for rule in doc["cases"]:
        verify(rule)
        p = rule["pattern"]
        require(
            p["profile"] == "signed"
            and p["weights"] == "*"
            and p["private"] == []
            and p["tails"] == {k: [0, None] for k in "abc"}
            and len(p["rows"]) == 3,
            "restricted signed pattern",
        )
        a, b, (gate, head, t) = p["rows"]
        require(
            [a, b] == [["or", [1], "a"], ["or", [-1], "b"]]
            and len(head) == 1
            and (gate, head[0]) in left
            and t == "c",
            "missing gate case",
        )
        left.remove((gate, head[0]))
        cost = 0
        for branch in rule["actions"]:
            require(
                branch["keep"] == [0, 1, 2] and not branch["emit"] and len(branch["pin"]) == 1,
                "invalid signed split",
            )
            (fixed,) = branch["pin"]
            settled = sum((fixed in body if op == "or" else -fixed in body) for op, body, _ in p["rows"])
            require(settled > 0, "missing decrease")
            cost += q**-settled
        costs.append(cost)
    require(not left, "missing third incidence")
    pair = doc["pair"]
    verify(pair)
    require(
        pair["pattern"]
        == dict(
            profile="signed",
            weights="*",
            private=[1],
            rows=[["or", [1], "a"], ["or", [-1], "b"]],
            tails={"a": [0, None], "b": [0, None]},
        )
        and pair["actions"] == [dict(pin=[], keep=[], emit=[["or", [], [0, 1]]])],
        "unsupported pair projection",
    )
    require(doc["conflict"] == [["pay", 0], ["satisfy", 0]], "missing conflict arm")
    # If two AND gates require different values of a shared variable,
    # enforcing the first settles both. Skipping it settles at least one.
    costs.append(1 / q + 1 / q**2)
    require(max(costs) <= 1, "bad conflict or gate price")
    return dict(
        parameter="m",
        q=str(q),
        maximum=str(max(costs)),
        ratio=doc["ratio"],
        classes=6,
        assumptions=[],
        terminal=str((1 + q ** (-int(r))) / q) if r.denominator == 1 else "bounded-by-one",
    )


def replay(doc):
    require(doc["format"] == "vcsp-policy-1" and doc["profile"] in ("signed", "minones"), "unknown policy")
    control = verify_hard(doc) if doc["profile"] == "minones" else verify_signed(doc)
    return dict(
        status="verified",
        scope="restricted-weights" if rational(doc.get("ratio", 0)) else "all-inputs",
        profile=doc["profile"],
        **control,
    )
