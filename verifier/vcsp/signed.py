"""Independent replay of typed local splits and the signed-to-OR interface."""

from itertools import combinations, combinations_with_replacement, product

from vcsp.core import fields, integer, rational, require

from .bounds import replay_weighted
from .local import verify


def threshold(value):
    ratio = rational(value)
    require(0 <= ratio <= 100 and ratio.denominator <= 100, "unsupported ratio")
    return ratio


def enough(q, r, slack):
    """Check slack >= q^-r using only integer powers."""
    return slack > 0 and slack**r.denominator * q**r.numerator >= 1


def split_domain(cut):
    # Enumerate both possible gate types for every occurrence. Keep
    # one ordering of each type, requiring a mixed OR variable.
    for a, b in ((cut, 1), (2, 2)):
        for gates in product(("or", "and"), repeat=a + b):
            if "or" not in gates[:a] or "or" not in gates[a:]:
                continue
            if any(xs != tuple(sorted(xs, reverse=True)) for xs in (gates[:a], gates[a:])):
                continue
            yield tuple((op, ((1 if (i < a) == (op == "or") else -1),)) for i, op in enumerate(gates))


def group_domain():
    # Place the two positive occurrences of each role into distinct
    # slots. Empty slots are discarded. Keep multiplicity of heads.
    domain = {}
    for n in (1, 2, 3):
        slots = range(2 * n)
        for alloc in product(combinations(slots, 2), repeat=n):
            pos = [tuple(i + 1 for i, pair in enumerate(alloc) if s in pair) for s in slots]
            rows = tuple(sorted(h for h in pos if h))
            domain[(tuple(range(-1, -1 - n, -1)),) + rows] = n
            if n == 2:
                domain[((-1,), (-2,)) + rows] = 2
    return domain


def actions(rule, profile, private):
    verify(rule)
    p = rule["pattern"]
    rows = p["rows"]
    require(
        p["profile"] == profile
        and p["private"] == private
        and p["weights"] == "*"
        and p["tails"] == {str(i): [0, None] for i in range(len(rows))}
        and all(t == str(i) for i, (_, _, t) in enumerate(rows)),
        "restricted tails, weights or roles",
    )
    for a in rule["actions"]:
        require(not a["emit"] and a["keep"] == list(range(len(rows))) and a["pin"], "expected pure pins")
    return tuple((op, tuple(h)) for op, h, _ in rows), [set(a["pin"]) for a in rule["actions"]]


def payment(doc, q, r):
    fields(doc, "groups", "paired")
    require(len(doc["paired"]) == 2 and q**2 >= 2, "missing exposed OR branch")
    for k, rule in enumerate(doc["paired"], 2):
        rows, pins = actions(rule, "weighted", [1])
        require(
            rows == (("or", (1,)),) * k + (("or", (-1, 2)),) and sorted(map(sorted, pins)) == [[-2, -1], [1]],
            "missing conditional exposure",
        )
    # Pay once and settle two ORs, or enforce and settle >=2 other
    # slots. A larger closed neighbourhood already gives (1,4).
    require(3 <= q**3 and 1 / q + q**-4 <= 1, "gate split too expensive")
    domain = group_domain()
    worst = 0
    shared = separate = 0
    count = len(domain)
    for rule in doc["groups"]:
        n = len(rule["pattern"]["private"])
        spec, arms = actions(rule, "weighted", list(range(1, n + 1)))
        heads = tuple(row for op, row in spec if op == "or")
        require(len(heads) == len(spec) and domain.pop(heads, None) == n, "unrecognized group")
        if n == 3:
            # One AND plus one guaranteed OR when enforced. After
            # payment the exposed heads determine guaranteed drops.
            cost = q**-2 + sum(q ** (-1 - sum(bool(a.intersection(h)) for h in heads)) for a in arms)
            worst = max(worst, cost)
        else:
            require(all(len(a) == n for a in arms), "incomplete pin at a skipped center")
            if len(heads[0]) == n:
                shared = max(shared, len(arms))
            separate = max(separate, len(arms))
    require(not domain and worst <= 1, "group coverage or price")
    # Groups without a private OR reservation occur only at isolated
    # vertices, and all their minority heads share the same position.
    require(enough(q, r, (q - 1) / shared), "unreserved skip too expensive")
    # Otherwise one distinct OR is paid for both choosing and skipping
    # the center. A conflicting neighbour can be chosen at ordinary cost.
    for size in (1, 2):
        require(enough(q, r, ((q**size - (size - 1)) * q - 1) / separate), "reserved skip too expensive")
    return dict(groups=count, shared=shared, maximum=str(worst), separate=separate)


def check_widths(doc, q, base, single):
    """Derive both drops for each possible triple of position widths."""
    fields(doc, "atom", "width", "contacts", "scale")
    unit = rational(doc["atom"])
    scale = integer(doc["scale"], 1, 4096)
    require(1 < unit and unit**scale <= q, "invalid fractional price")
    w = doc["width"]
    h = doc["contacts"]
    require(
        type(w) is list and type(h) is list and 3 <= len(w) <= 9 and len(h) == 4,
        "incomplete width or incidence prices",
    )
    for seq in (w, h):
        require(
            seq[0] == 0 and all(integer(n, 0, scale) >= 0 for n in seq) and sorted(seq) == seq,
            "invalid counter prices",
        )
    require(
        2 * h[3] <= scale and all(n * (1 << i) <= scale * ((1 << i) - 1) for i, n in enumerate(w)),
        "initial price exceeds expected coverage",
    )
    require(unit ** h[2] >= single and unit ** w[2] >= base, "unpaid weighted continuation")
    step = min(h[i] - h[i - 1] for i in range(1, 4))
    # A rejected triple shortens three distinct positions. Taking
    # it removes them and drops a contact for each other occurrence.
    # Width len(w) stands for the entire constant-price tail.
    worst = count = 0
    for widths in combinations_with_replacement(range(1, len(w) + 1), 3):
        a = b = h[3]
        for d in widths:
            price = w[min(d, len(w) - 1)]
            a += price - w[d - 1]
            b += price + (d - 1) * step
        worst = max(worst, unit**-a + unit**-b)
        count += 1
    require(worst <= 1, "unpaid triple of widths")
    return dict(cases=count, scale=scale, step=step, cap=len(w) - 1)


def replay(doc):
    fields(
        doc,
        "format",
        "profile",
        "point",
        "ratio",
        "cases",
        "conflict",
        "cut",
        "choice",
        "widths",
        "residual",
        "payment",
    )
    fields(doc["point"], "m")
    q, r = rational(doc["point"]["m"]), threshold(doc["ratio"])
    cut = integer(doc["cut"], 3, 4)
    require(
        q > 1
        and doc["choice"] == ["minimum-degree", "take-member", "skip-closed"]
        and doc["conflict"] == [["pay", 0], ["satisfy", 0]],
        "missing graph transition",
    )
    # At a minimum-degree center with j slots in its closed
    # neighbourhood, each take settles >=j and each skip settles j.
    # q^j - j grows from j=3 onward.
    require(all(enough(q, r, q**j - j) for j in (1, 2, 3)) and q**3 * (q - 1) >= 1, "unpaid graph tail")
    unseen = set(split_domain(cut))
    prices = []
    for rule in doc["cases"]:
        rows, arms = actions(rule, "signed", [])
        require(rows in unseen, "unknown split")
        unseen.remove(rows)
        price = 0
        for arm in arms:
            (v,) = arm
            settled = sum((op == "or") == (v in h) for op, h in rows)
            price += q**-settled
        prices.append(price)
    require(not unseen and prices and max(prices) <= 1, "uncovered or expensive split")
    if cut == 4:
        groups = payment(doc["payment"], q, r)
    else:
        require(doc["payment"] is None, "unexpected group transitions")
        groups = None
    # A minority unit at degree four is NOT discounted. Pass only
    # degree-three residuals directly to the inner OR strategy.
    sub = replay_weighted(doc["residual"])
    point = doc["residual"]["point"]
    fields(point, "m", "degree3", "degree4", "low_units")
    base = rational(point["m"])
    single = base * rational(point["degree3"]) * rational(point["low_units"])
    if cut == 3:
        require(doc["widths"] is None and single**2 <= q and base**4 <= q**3, "unpaid positive remainder")
        widths = None
    else:
        widths = check_widths(doc["widths"], q, base, single)
    return dict(
        parameter="m",
        q=str(q),
        maximum=str(max(prices)),
        ratio=doc["ratio"],
        classes=len(prices),
        assumptions=[],
        widths=widths,
        cut=cut,
        groups=groups,
        residual=sub["q"],
        graph="all closed neighbourhood sizes",
    )
