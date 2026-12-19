"""Compose hard-clause covers by changing one trial representative at a time.

An update is a signed partial assignment. It records the value of the
representative just dropped. Thus a newly false clause always contains
a literal already fixed on this path, even if the literal is positive.
"""

from collections import Counter
from fractions import Fraction

from .core import require
from .hard import configurations, learn


def key(rule):
    return tuple(tuple(h) for _, h, _ in rule["pattern"]["rows"])


def profiles(cases):
    """Repeatedly used subprograms have cost a + b*c for continuation c."""
    return {
        key(r): tuple((sum(v > 0 for v in a["pin"]), min(a["pin"]) < 0) for a in r["actions"]) for r in cases
    }


def feasible(q, costs, levels):
    initial, later = [], []
    for rows, pins in costs.items():
        a = sum(q**-n for n, change in pins if not change)
        b = sum(q**-n for n, change in pins if change)
        initial.append((a, b))
        if len(rows[-1]) <= 2:
            later.append((a, b))
    # With a finite horizon the last change simply becomes a real
    # subproblem. Otherwise solve for the least inductive upper bound.
    c = 1
    if levels is None:
        c = 0
        for a, b in later:
            if b > 1 or (b == 1 and a):
                return None
            if b < 1:
                c = max(c, a / (1 - b))
    else:
        for _ in range(levels - 1):
            c = max(a + b * c for a, b in later)
    if c <= 1 and all(a + b * c <= 1 for a, b in initial):
        return c
    return None


def fit(depth):
    """Refit the base and continuation price for generated local covers."""
    scale = 10**12
    q = Fraction(3)
    tried = [*range(1, 7), None] if depth is None else [depth]
    while True:
        cases = [learn(rows, q, repair=True) for rows in configurations(False)]
        costs = profiles(cases)
        choices = []
        for levels in tried:
            lo, hi = scale, 3 * scale
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if feasible(Fraction(mid, scale), costs, levels) is not None:
                    hi = mid
                else:
                    lo = mid
            choices.append((Fraction(hi, scale), levels))
        better, picked = min(choices, key=lambda x: x[0])
        if better >= q:
            credit = feasible(q, costs, picked)
            require(credit is not None, "no feasible cover at this budget")
            break
        q = better
    return dict(
        format="vcsp-policy-1",
        profile="minones",
        point={"k": str(q)},
        cases=cases,
        observations="conflicts",
        depth=picked,
        credit=str(credit),
    )


def bind(owner, rules, negative, positive):
    """Preserve coincidences, including a positive in an offending triple."""
    roles = []
    for v in sorted(negative):
        roles.extend([v] + [x for x in owner[v] if x != v])
    rows = [tuple(range(i + 1, i + 4)) for i in range(0, len(roles), 3)]
    roles.extend(sorted(positive - set(roles)))
    require(len(roles) == len(set(roles)), "overlapping cost ownership")
    tail = tuple(-s[0] for s in rows) + tuple(i for i, v in enumerate(roles, 1) if v in positive)
    if not tail:  # every literal is already fixed to false
        return
    for pins in rules[tuple(rows + [tail])]:
        yield tuple(roles[i - 1] if i > 0 else -roles[-i - 1] for i in pins)


def streams(owner, rules, clauses, selected, starting, depth, stats):
    """A stream of real exits, possibly cut short by an improved trial.

    No recursive solver work starts until an entire pass has succeeded.
    The second pass repeats the same traversal to keep space polynomial.
    """

    def visit(trial, fixed, conflict, remaining):
        if stats is not None:
            stats["trial-nodes"] += 1
        negative, positive = set(), set()
        for v in clauses[conflict]:
            require(v not in fixed, "a trial disagrees with a fixed literal")
            if -v not in fixed:
                (negative if v < 0 else positive).add(abs(v))
        require(not fixed or len(negative) + len(positive) <= 2, "missing incident witness")
        for pins in bind(owner, rules, negative, positive):
            require(all(x not in fixed and -x not in fixed for x in pins), "repeated assignment")
            locked = fixed.union(pins)
            dropped = {-v for v in pins if v < 0}
            if remaining == 1 or not dropped:
                yield None, tuple(sorted(locked))
                continue
            updated = (trial - dropped).union(v for v in pins if v > 0)
            require(len(updated) == len(trial), "invalid change of representatives")
            current = bad(clauses, updated)
            if len(current) < len(starting):
                yield updated, None
                return
            # The first clause stays repaired: its dropped representative
            # is locked to false. Some initially satisfied clause broke.
            witness = min(current - starting)
            yield from visit(updated, locked, witness, None if remaining is None else remaining - 1)

    yield from visit(selected, frozenset(), min(starting), depth)


def bad(clauses, selected):
    return frozenset(i for i, c in enumerate(clauses) if not any((abs(x) in selected) == (x > 0) for x in c))


class Exits:
    """The first pass counts pin costs. Replay produces children lazily."""

    def __init__(self, counts, args):
        self.counts, self.args = counts, args

    def price(self, q):
        return sum(n * q**-d for d, n in self.counts.items())

    def __iter__(self):
        for better, pins in streams(*self.args, None):
            require(better is None, "inconsistent second pass")
            yield pins


def plan(doc, triples, clauses, stats=None):
    owner = {v: g for g in triples for v in g}
    rules = {key(r): [a["pin"] for a in r["actions"]] for r in doc["cases"]}
    selected = frozenset(c[0] for c in triples)
    for _ in range(len(clauses) + 1):
        starting = bad(clauses, selected)
        if not starting:
            return "satisfied", sorted(selected)
        args = (owner, rules, clauses, selected, starting, doc["depth"])
        counts = Counter()
        for better, pins in streams(*args, stats):
            if better is not None:
                selected = better
                if stats is not None:
                    stats["trial-restarts"] += 1
                break
            counts[sum(v > 0 for v in pins)] += 1
        else:
            return "conflicts", Exits(counts, args)
    raise ValueError("the violation count must decrease")
