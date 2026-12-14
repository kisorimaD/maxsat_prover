"""Independent terminal replay, adapted from minones/check_certificate.py.

The dispatcher supplies disjoint PP, CHH and LHM blocks. In a compatible
active block one current one is charged to a nonempty target. All ones
outside active blocks are fixed. Thus weight pruning never removes a path
compatible with a feasible target.
"""

from fractions import Fraction as F
from itertools import product

from ..formula import require_fields


def check(ok, *msg):
    if not ok:
        raise ValueError(msg)


def rational(text):
    check(type(text) is str, "expected rational string")
    try:
        return F(text)
    except ZeroDivisionError as exc:
        raise ValueError("zero denominator") from exc


def validate_blocks(formula, marks, blocks):
    """Check that the concrete terminal satisfies the symbolic request assumptions."""
    pairs = {frozenset(p) for p in marks}
    triples = {
        frozenset(c)
        for c in formula
        if len(c) == 3 and min(c) > 0 and not any(p.issubset(c) for p in pairs)
    }
    roles = {}
    seen_pairs, seen_triples = set(), set()
    for word, row in blocks:
        check(word in ("PP", "CHH", "LHM") and len(row) == len(word), "block shape")
        for v, role in zip(row, word):
            check(v not in roles, "intersecting blocks")
            roles[v] = role
        (seen_pairs if word == "PP" else seen_triples).add(frozenset(row))
    check(seen_pairs == pairs and seen_triples == triples, "block coverage")
    check(all(tuple(sorted(p)) in formula for p in pairs), "missing marked clause")
    strong = set()
    for c in formula:
        if len(c) != 3:
            continue
        neg = [-x for x in c if x < 0]
        pos = [roles.get(x, "X") for x in c if x > 0]
        if len(neg) == 1:
            if roles.get(neg[0]) in ("C", "L"):
                check(pos == ["P", "P"], "distinguished variable has a witness")
            if set(pos).isdisjoint("PCL"):
                strong.add(neg[0])
        if len(neg) == 2 and all(roles.get(v) == "C" for v in neg):
            check(pos == ["P"], "unprocessed coupled triples")
    for word, row in blocks:
        if word == "CHH":
            check(strong.issuperset(row[1:]), "missing critical witnesses")
        if word == "LHM":
            check(row[2] not in strong, "strong M witness")
    return roles


def structural(pos, neg, beta):
    """Enumerate possible false clauses over original roles.

    X denotes a variable outside blocks. Its negative request is fixed,
    so costs zero. Fixed literals of other roles only reduce the sum.
    """
    maximum = F(0)
    count = 0
    for width in range(1, 4):
        for signs in range(width + 1):
            for word in product("PCHLMX", repeat=width):
                minus, plus = word[:signs], word[signs:]
                if width == 3:
                    if not minus:
                        continue  # PP inside the triple or a whole CHH/LHM
                    if signs == 1:
                        # C and L lack a witness. M lacks a strong witness.
                        if minus[0] in "CL" and plus != ("P", "P"):
                            continue
                        if minus[0] == "M" and set(plus).isdisjoint("PCL"):
                            continue
                    if minus == ("C", "C") and plus != ("P",):
                        continue  # the coupled test would have fired
                cost = sum(neg.get(x, 0) for x in minus) + sum(pos.get(x, beta) for x in plus)
                check(cost <= 1, "false clause", minus, plus)
                maximum = max(maximum, cost)
                count += 1
    return count, maximum


def coupled(actions, beta, mu, *, manual=True):
    """Indices 1..6 name two disjoint triples, 7 the consequence.
    A strong witness avoids both C variables and its own head. Each
    branch uses at most one such pair. The consequence cannot equal
    either C (tautology). All other identifications restrict the row
    universe and preserve the distinct pins and free endpoints per branch.
    """
    if manual:
        check(actions==[[[2],[[8,9]]],[[3],[[10,11]]],[[1,5],[[12,13]]],
                        [[1,6],[[14,15]]],[[1,4,7],[]]], "manual coupled rule")
    check(type(actions) is list and actions, "empty coupled cover")
    for action in actions:
        check(type(action) is list and len(action)==2, "coupled action")
        pins, pairs = action
        check(type(pins) is list and 1<=len(pins)<=3 and
              all(type(x) is int and 1<=x<=7 for x in pins) and len(set(pins))==len(pins),
              "coupled pins")
        check(7 not in pins or set(pins)<={1,4,7}, "consequence aliases a head")
        check(type(pairs) is list and len(pairs)<=1, "coupled pairs")
        if pairs:
            check(type(pairs[0]) is list and all(type(x) is int for x in pairs[0])
                  and any(pairs[0]==[8+2*j,9+2*j] and set(pins)<={1,4,h}
                          for j,h in enumerate((2,3,5,6))), "witness aliases a pin")
    total = sum(beta ** len(pins) * mu ** len(pairs) for pins, pairs in actions)
    check(total <= 1, "coupled budget")
    requirements = [
        (1, 2, 3),
        (4, 5, 6),
        (-1, -4, 7),
        (-2, 8, 9),
        (-3, 10, 11),
        (-5, 12, 13),
        (-6, 14, 15),
    ]
    for bits in product((False, True), repeat=15):
        if all(any(bits[abs(x) - 1] == (x > 0) for x in row) for row in requirements):
            check(
                any(
                    all(bits[x - 1] for x in pins) and all(bits[x - 1] or bits[y - 1] for x, y in pairs)
                    for pins, pairs in actions
                ),
                "uncovered coupled row",
                bits,
            )
    return total


def positive_targets(n):
    return ["".join(p) for p in product("01", repeat=n) if "1" in p]


def validate_policy(data, pos, neg):
    """Worst request, best compatible answer, then the worst next request."""
    states = {"PP", "CHH", "HCH", "HHC", "LHM", "LMH", "MLH", "MHL", "HLM", "HML"}
    states |= {row[1:] for row in states if len(row) == 3}
    check(set(data) == states)
    price = {}
    transitions = 0
    for name in sorted(states, key=lambda x: (len(x), x)):
        caps = [neg[name[0]]] + [pos[x] for x in name[1:]]
        n = len(caps)
        table = data[name]
        check(type(table) is list and len(table) == n, "repair arity")
        start = "1" + "0" * (n - 1)
        result = {t: F(1) for t in positive_targets(n)}
        for j, actions in enumerate(table):
            check(
                type(actions) is list
                and actions
                and all(type(x) is list and len(x) == 2 for x in actions),
                "repair actions",
            )
            check(sum(rational(z) for move, z in actions) <= caps[j], name, j, "local budget")
            for move, z in actions:
                check(type(move) is str and 0 < rational(z) <= 1)
                if move == "0P":
                    check(j == 0 and n == 3)
                else:
                    check(len(move) == n and set(move) <= set("01*") and "1" in move)
                    check(move[j] in "01" and move[j] != start[j])
                    check(name != "PP" or "*" not in move)
                # Every transition fixes at least the requested free variable.
                # 0P keeps a shorter nonempty active block. All other moves
                # fix a one, so the original block stays satisfied forever.
                check(move == "0P" or move.count("*") < n, "repair rank")
                transitions += 1
            for t in result:
                if t[j] == start[j]:
                    continue
                prices = []
                for move, z in actions:
                    if move == "0P":
                        if t[0] == "0" and t[1:] in price[name[1:]]:
                            prices.append(rational(z) * price[name[1:]][t[1:]])
                    elif all(y == "*" or x == y for x, y in zip(t, move)):
                        w = rational(z)
                        for i, (wanted, state) in enumerate(zip(t, move)):
                            if wanted == "1" and state == "*":
                                w *= pos[name[i]]
                        prices.append(w)
                check(prices, "uncovered request", name, j, t)
                result[t] = min(result[t], max(prices))
        price[name] = result
    return price, transitions


def validate_orders(data, price, beta, mu):
    check(set(data) == {"PP", "CHH", "LHM"})
    ratios = {}
    for block in ("PP", "CHH", "LHM"):
        n = len(block)
        orders = data[block]
        check(
            type(orders) is list and orders and all(type(x) is list and len(x) == 2 for x in orders),
            "distribution",
        )
        check(sum(rational(z) for order, z in orders) == 1)
        for order, z in orders:
            check(type(order) is str and sorted(order) == list("012"[:n]) and rational(z) > 0)
        for t in positive_targets(n):
            ave = F(0)
            for order, z in orders:
                entry = "".join(block[int(i)] for i in order)
                raw = "".join(t[int(i)] for i in order)
                ave += rational(z) * price[entry][raw]
            ratio = ave * (mu if n == 2 else 1) / beta ** t.count("1")
            check(ratio > F(1000009, 1000000), "mean coverage", block, t, ratio)
            ratios[block + " " + t] = ratio
    return ratios


def terminal(doc, beta, mu):
    require_fields(doc, {"kind", "negative", "positive", "policy", "orders", "packet"}, "repair")
    check(doc["kind"] == "repair", "expected repair")
    for key in ("positive", "negative", "policy", "orders"):
        check(type(doc[key]) is dict, key)
    pos = {k: rational(x) for k, x in doc["positive"].items()}
    neg = {k: rational(x) for k, x in doc["negative"].items()}
    check(set(pos) == set(neg) == set("PCHLM"), "roles")
    check(
        all(0 < x <= beta for x in pos.values()) and all(0 < x < 1 for x in neg.values()), "request caps"
    )
    count, maximum = structural(pos, neg, beta)
    prices, transitions = validate_policy(doc["policy"], pos, neg)
    ratios = validate_orders(doc["orders"], prices, beta, mu)
    packet = doc["packet"]
    check(
        packet
        == dict(
            lemma="greedy-packet-v1",
            size="ceil(log8(k+2))",
            orders="independent",
            pruning="suffix-maximum",
            margin="1000009/1000000",
        ),
        "packet lemma premises",
    )
    # Independent choices multiply the per-target expectations. Products
    # over b blocks have at most (b+1)^alphabet distinct thresholds.
    alphabet = {
        value * (mu if block == "PP" else 1) / beta ** row.count("1")
        for block, table in prices.items()
        if block == "PP" or len(block) == 3
        for row, value in table.items()
    }
    check(min(alphabet) > 0 and min(ratios.values()) > rational(packet["margin"]) > 1, "packet margin")
    return dict(
        transitions=transitions,
        requests=count,
        worst_request=str(maximum),
        targets=len(ratios),
        minimum_ratio=str(min(ratios.values())),
        alphabet=len(alphabet),
        packet=packet,
    ), prices


if __name__ == "__main__":
    import argparse
    import json
    from pathlib import Path

    from ..check import unique_json_object

    parser = argparse.ArgumentParser(description="Check a Min-Ones terminal at q=2.3776 and mu=0.7611")
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    try:
        doc = json.loads(args.certificate.read_text(), object_pairs_hook=unique_json_object)
        report, _ = terminal(doc, F(625, 1486), F(7611, 10000))
    except (ValueError, OSError, RecursionError) as error:
        parser.exit(1, f"invalid repair certificate: {error}\n")
    print(json.dumps(report, indent=2))
