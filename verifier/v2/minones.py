"""Replay a Min-Ones strategy without consulting the search or a SAT solver."""

from fractions import Fraction as F
from itertools import product

from ..formula import require_fields
from .repair import check, coupled, rational, terminal

# Independent local obligations. The trigger guard belongs to the dispatcher.
CASES = {
    "marked-1": ([(1, 2, 3)], [(1, 4)]),
    "marked-2": ([(1, 2, 3)], [(1, 4), (2, 5)]),
    "overlap-1": ([(1, 2, 3), (1, 4, 5)], []),
    "overlap-2": ([(1, 2, 3), (1, 2, 4)], []),
    "trigger-free": ([(1, 2)], []),
    "trigger-marked": ([(1, 2)], [(1, 3)]),
}
PRIORITY = ["marked-2", "marked-1", "overlap", "trigger", "classify", "coupled", "repair"]


def cover(node, name, beta, mu):
    require_fields(node, {"kind", "id", "origin", "rows", "actions", "cost"}, "cover")
    check(node["kind"] == "cover" and node["id"] == name and node["origin"] == "synthesized", name)
    clauses, marks = CASES[name]
    n = max(map(max, clauses + marks))
    choices = node["actions"]
    check(type(choices) is list and choices, "empty cover", name)
    price = F(0)
    for action in choices:
        check(type(action) is list and len(action) == 2, "action", name)
        pins, pairs = action
        check(type(pins) is list and type(pairs) is list and (pins or pairs), "no progress", name)
        check(all(type(x) is int and 1 <= abs(x) <= n for x in pins), "bad pin")
        fixed = set(map(abs, pins))
        check(len(fixed) == len(pins), "duplicate pin")
        occupied = fixed.copy()
        removed = 0
        for edge in marks:
            if fixed.intersection(edge):
                # Deleting an old mark requires a true endpoint. Every
                # formerly redundant triple containing it is then satisfied.
                check(set(pins).intersection(edge), "broken mark", name)
                removed += 1
            else:
                occupied.update(edge)
        # Pins only delete clauses or shorten them. A surviving working
        # triple gains at most one hit per new edge (two make it redundant).
        # Global h starts at 0. Priority makes this the current maximum.
        h = len(marks) if name.startswith("marked") else 0
        check(h + len(pairs) <= 2, "third marked endpoint", name)
        for edge in pairs:
            check(
                type(edge) is list
                and len(edge) == 2
                and all(type(x) is int and 1 <= x <= n for x in edge)
                and edge[0] != edge[1],
                "invalid pair",
                name,
            )
            check(occupied.isdisjoint(edge), "occupied endpoint", name)
            occupied.update(edge)
        # Lexicographic rank (free variables, unmarked free variables).
        # A child keeps the full restricted parent and conjoins its new
        # edges. Undoing pins restores a solution and spends exactly #ones.
        ones = sum(x > 0 for x in pins)
        check((n - len(pins), n - len(occupied)) < (n, n - 2 * len(marks)), "rank")
        price += beta**ones * mu ** (len(pairs) - removed)
    rows = 0
    for bits in product((False, True), repeat=n):

        def satisfies(edges):
            return all(any(bits[v - 1] for v in edge) for edge in edges)

        if satisfies(clauses + marks):
            rows += 1
            check(
                any(
                    satisfies(edges) and all(bits[abs(x) - 1] == (x > 0) for x in pins)
                    for pins, edges in choices
                ),
                "uncovered row",
                name,
                bits,
            )
    check(type(node["rows"]) is int and node["rows"] == rows, "row count", name)
    check(rational(node["cost"]) == price, "wrong local price", name)
    # Each head of a triggered triple may independently have either type.
    # Three times the larger guarded price bounds every mixed triple.
    total = price * (3 * beta if name.startswith("trigger") else 1)
    check(total <= 1, "over budget", name)
    return total


def verify_minones(header, records):
    check(
        header
        == dict(
            kind="header",
            format="local-proof-v2",
            profile="minones-v2",
            objective="hamming-budget",
            q="1486/625",
            mu="7611/10000",
            operations=["pin_one", "pin_zero", "mark_pair", "reject"],
            priority=PRIORITY,
        ),
        "invalid Min-Ones dispatcher",
    )
    beta, mu = 1 / F(header["q"]), F(header["mu"])
    check(0 < beta < mu < 1, "nonrejecting node must have mass at least one")
    costs = {name: cover(next(records, None), name, beta, mu) for name in CASES}
    joint = next(records, None)
    require_fields(joint, {"kind", "origin", "actions"}, "coupled")
    check(joint["kind"] == "coupled" and joint["origin"] in ("manual","synthesized"), "expected manual rule")
    costs["coupled"] = coupled(joint["actions"], beta, mu, manual=joint["origin"]=="manual")
    stats, _ = terminal(next(records, None), beta, mu)
    check(
        next(records, None) == dict(kind="root", child="dispatcher") and not any(True for _ in records),
        "invalid root or trailing data",
    )
    report = dict(
        profile="minones-v2",
        origin="synthesized",
        status="conditional",
        open=0,
        nodes=8,
        q=header["q"],
        mu=header["mu"],
        synthesized=list(CASES),
        sat_oracle=False,
        manual=[
            "priority and witness classification",
            "coupled (five branches)",
            "repair move grammar and role price parameterization",
        ],
        lemmas=[
            dict(
                id="greedy-packet-v1",
                scope="disjoint PP, CHH and LHM blocks",
                nodes=["repair"],
                statement=(
                    "For independent block orders with finite positive ratio alphabet "
                    "and uniform expected coverage A>1, logarithmic packets admit "
                    "polynomial greedy covers with uniformly bounded product of prices. "
                    "Suffix-maximum pruning enumerates viable launches with polynomial delay."
                ),
            )
        ],
        costs={k: str(v) for k, v in costs.items()},
        terminal=stats,
    )
    if joint["origin"]=="synthesized":
        report["manual"].remove("coupled (five branches)")
        report["synthesized"].append("coupled")
    return report, costs
