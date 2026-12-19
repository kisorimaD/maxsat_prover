"""Synthesize a cover of the optimum rows of an open configuration."""

import subprocess
from functools import lru_cache
from itertools import combinations
from math import lcm
from pathlib import Path

from .core import assignments, fields, integer, literals, rational, require, truth
from .pattern import RULE, action, names, validate, validate_action


def effects(pattern, actions, outside=()):
    """Local guaranteed drops. An external occurrence cannot pay twice.

    outside lists literals guaranteed to occur in an additional OR clause.
    The matcher checks the premise on each binding. Marks are an optional
    local ranking coordinate; the caller must establish disjointness and
    its induction invariant before using it as a global time bound.
    """
    validate(pattern)
    require(pattern["profile"] == "weighted" or not outside, "unsupported external credits")
    require(
        set(map(abs, literals(outside))) <= names(pattern) - set(pattern["private"]),
        "outside fact must refer to a public port",
    )
    result = []
    for a in actions:
        require(validate_action(pattern, a), "illegal transition")
        pins = set(a["pin"])
        if pattern["profile"] == "minones":
            gain = sum(x > 0 for x in pins)
            marks = sum(
                len(h) == 2 and not ids and all(x > 0 and x not in pins and -x not in pins for x in h)
                for _, h, ids in a["emit"]
            )
            result.append([-gain, marks])
        else:
            drop = len(pattern["rows"]) - len(a["keep"]) - len(a["emit"])
            if pattern["weights"] == "layer":
                drop -= min(len(pattern["rows"]) - 1, len(pattern["rows"]) - len(a["keep"]))
            for i in a["keep"]:
                op, row, tail = pattern["rows"][i]
                fixed = tail is None or pattern["tails"][tail][1] == 0
                done = all(x in pins or -x in pins for x in row) and fixed
                sign = 1 if op == "or" else -1
                drop += done or any(sign * x in pins for x in row)
            drop += bool(pins.intersection(outside))
            result.append([-drop, 0])
    return result


def reprice(pattern, actions, q, mark=1, outside=()):
    point, discount = rational(q), rational(mark)
    require(point > 1 and 0 < discount <= 1, "bad local prices")
    deltas = effects(pattern, actions, outside)
    costs = [point**d * discount**r for d, r in deltas]
    return dict(deltas=deltas, costs=list(map(str, costs)), sum=str(sum(costs)))


def candidates(pattern, grammar):
    fields(grammar, "literals", "max_pins", "add", "outside")
    pins = literals(grammar["literals"])
    require(set(map(abs, pins)) <= names(pattern) and len(set(pins)) == len(pins), "bad pin list")
    maximum = integer(grammar["max_pins"], 1, len(names(pattern)))
    marks = grammar["add"]
    require(type(marks) is list and (not marks or pattern["profile"] == "minones"), "bad additions")
    for mark in marks:
        require(
            len(set(literals(mark))) == len(mark) == 2 and set(mark) <= names(pattern),
            "expected pair of distinct positive names",
        )
    for k in range(1, maximum + 1):
        for chosen in combinations(pins, k):
            busy = set(map(abs, chosen))
            if len(busy) != k:
                continue
            yield action(pattern, chosen)
            for pair in marks:
                if busy.isdisjoint(pair):
                    yield action(pattern, chosen, emit=[["or", pair, []]])


def obligations(pattern, options):
    """Each requirement is the set of action IDs realizing one boundary optimum.

    Retaining all tied witnesses is important. For symbolic weights each
    inclusion-minimal support can be made the unique cheapest support.
    """
    vs = names(pattern)
    local = set(pattern["private"])
    ports = sorted(vs - local)
    rows = pattern["rows"]
    weights = pattern["weights"]
    if weights == "layer":
        weights = [1] * len(pattern["rows"])
    tags = sorted(pattern["tails"])
    constraints = {}
    for j, a in enumerate(options):
        for clause in [[x] for x in a["pin"]] + [row for _, row, _ in a["emit"]]:
            key = tuple(clause)
            constraints[key] = constraints.get(key, 0) | 1 << j

    def compatible(true):
        options_left = (1 << len(options)) - 1
        for clause, mask in constraints.items():
            if not any(truth(x, true) for x in clause):
                options_left &= ~mask
        return options_left

    needs = set()
    for external in assignments(ports):
        choices = []
        for private in assignments(sorted(local)):
            true = private | external
            unsatisfied = []
            for i, (op, args, t) in enumerate(rows):
                # None means an unavoidable penalty, otherwise the
                # indicated tail can still satisfy this gate.
                if op == "or":
                    if not any(truth(x, true) for x in args):
                        unsatisfied.append((i, t))
                elif not all(truth(x, true) for x in args):
                    unsatisfied.append((i, None))
                elif t is not None:
                    unsatisfied.append((i, t))
            choices.append((len(private), unsatisfied, compatible(true)))
        for live in assignments(tags):
            if any(
                hi == 0 and (t in live) != (op == "and")
                for op, _, t in rows
                if t
                for _, hi in [pattern["tails"][t]]
            ):
                continue
            optima = {}
            for ones, missed, usable in choices:
                bad = [i for i, t in missed if t is None or t not in live]
                if weights == "hard":
                    if bad:
                        continue
                    key = ones
                elif weights == "*":
                    key = sum(1 << i for i in bad)
                else:
                    key = sum(weights[i] for i in bad)
                optima[key] = optima.get(key, 0) | usable
            if weights == "*":
                needs.update(
                    v for mask, v in optima.items() if not any(t != mask and t & mask == t for t in optima)
                )
            elif optima:
                needs.add(optima[min(optima)])
            if 0 in needs:
                return None, dict(ports=sorted(external), true_tails=sorted(live))
    # A row allowing a superset is redundant.
    hard = []
    for r in sorted(needs, key=lambda x: (x.bit_count(), x)):
        if not any(r & h == h for h in hard):
            hard.append(r)
    return hard, None


def cover(obligations, costs, *, native=True):
    """Minimum nonnegative rational cover. Python fallback for an unbuilt checkout."""
    worker = Path(__file__).resolve().parents[1] / "obj" / "vcsp-cover"
    masks = [sum(1 << i for i, r in enumerate(obligations) if r >> j & 1) for j in range(len(costs))]
    n = len(obligations)
    require(n and all(c > 0 for c in costs), "empty cover problem or price")
    if native and worker.is_file():
        common = lcm(*(c.denominator for c in costs))
        data = [f"{n} {len(masks)}"] + [f"{int(common * c)} {m:0{n}b}" for m, c in zip(masks, costs)]
        answer = subprocess.run(
            [worker], input="\n".join(data) + "\n", text=True, capture_output=True, check=True
        )
        return list(map(int, answer.stdout.split()))

    # Match include/cover_problem.h even on ties. The first minimum
    # price wins among identical masks. The remaining candidates are
    # visited in lexicographic order of their *row lists*, not IDs.
    cheapest = {}
    for j, mask in enumerate(masks):
        if mask and (mask not in cheapest or costs[j] < costs[cheapest[mask]]):
            cheapest[mask] = j
    ordered = [(tuple(i for i in range(n) if m >> i & 1), j) for m, j in cheapest.items()]
    choices = [[] for _ in range(n)]
    for indices, j in sorted(ordered):
        for i in indices:
            choices[i].append(j)

    @lru_cache(None)
    def visit(left):
        if not left:
            return 0, ()
        first = (left & -left).bit_length() - 1
        best = None
        for j in choices[first]:
            val, suffix = visit(left & ~masks[j])
            price = costs[j] + val
            if best is None or price < best[0]:
                best = price, (j,) + suffix
        require(best is not None, "no cover")
        return best

    return list(visit((1 << n) - 1)[1])


def synthesize(pattern, grammar, q, mark=1, *, native=True, fixed=(), allowed=None):
    validate(pattern)
    options = [a for a in candidates(pattern, grammar) if allowed is None or allowed(a)]
    require(all(a in options for a in fixed), "a requested branch is outside the current grammar")
    locked = list(dict.fromkeys(options.index(a) for a in fixed))
    prices = reprice(pattern, options, q, mark, grammar["outside"])
    needs, missing = obligations(pattern, options)
    if missing is not None or not needs:
        return dict(status="incomplete", open=missing or "no feasible rows", candidates=len(options))
    remaining = [row for row in needs if not any(row >> i & 1 for i in locked)]
    chosen = locked + (
        cover(remaining, list(map(rational, prices["costs"])), native=native) if remaining else []
    )
    actions = [options[i] for i in chosen]
    rule = dict(format=RULE, pattern=pattern, actions=actions)
    return dict(
        rule=rule,
        candidates=len(options),
        obligations=len(needs),
        fixed=len(locked),
        ranking=reprice(pattern, actions, q, mark, grammar["outside"]),
    )
