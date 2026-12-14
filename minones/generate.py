"""Min-Ones cover search and rational vertex enumeration.

Repair parameter search and simplex enumeration ported from
weighted_maxsat_np/minones/synthesize.py. No stored strategy is read.
"""

import json
import subprocess
from fractions import Fraction as F
from itertools import combinations, permutations
from pathlib import Path

from verifier.check import unique_json_object

PROFILE = Path(__file__).resolve().parents[1] / "profiles/minones.json"


def search(executable, cases, beta, mu):
    lines = [f"{beta.numerator} {beta.denominator} {mu.numerator} {mu.denominator}"]
    for clauses, old in cases.values():
        n = max(map(max, clauses + old))
        lines.append(f"{n} {len(clauses)} {len(old)}")
        for row in clauses + old:
            lines.append(" ".join(map(str, [len(row), *row])))
    raw = subprocess.check_output(
        [executable, "minones-covers"], text=True, input="\n".join(lines) + "\n"
    )
    return dict(zip(cases, map(json.loads, raw.splitlines()), strict=True))


# Roles C,H,H form a critical triple, L,H,M an ordinary triple, P,P a mark.
# The step sizes in this search are research parameters. The independent
# checker verifies every inequality without relying on search monotonicity.
ETA = F(3455, 100000)
GAP = F(7188, 100000)
MARGIN = F(100001, 100000)
BLOCKS = ("PP", "CHH", "LHM")


def search_marked(b):
    # Choose the largest allowed multipliers on this rational grid, then
    # maximize the worse of the two expected guarantees on a marked pair.
    c = (1 - b) / 2 + ETA
    mu = next(F(i, 10000) for i in range(9999, 5000, -1) if b + F(i, 10000) ** 2 < 1)
    u = next(F(i, 10000) for i in range(4000, 3000, -1) if 2 * F(i, 10000) + c < 1)
    score, s = max(
        (min(mu * (1 + s) / 2 / b, mu * (u - s) / b**2), s)
        for s in (F(i, 10000) for i in range(1, 1501))
    )
    if score < MARGIN:
        raise ArithmeticError("no marked policy with enough slack")
    return mu, s, u


def prices(b, s, u):
    a = 1 - 2 * b
    d = (1 - b) / 2
    pos = {"C": b - GAP, "L": b - GAP, "H": b, "M": b, "P": u}
    neg = {"C": d + ETA, "L": d - ETA, "H": a, "M": a + GAP, "P": s}
    return neg, pos


def all_states():
    states = {"PP"}
    for block in BLOCKS[1:]:
        for order in permutations(block):
            states.add("".join(order))
            states.add("".join(order[1:]))
    return sorted(states, key=lambda x: (len(x), x))


def policy(neg, pos):
    data = {}
    for state in all_states():
        a, b = state[:2]
        f = neg[a]
        x = pos[b]
        if len(state) == 2:
            data[state] = [[["01", f]], [["01", f], ["11", x - f]]]
        else:
            e = neg[b]
            y = pos[state[2]]
            second = [["*1*", x]] if x * pos[a] > x - f else [["01*", f], ["11*", x - f]]
            data[state] = [
                [["0P", f]],
                second,
                [["001", f * e], ["011", f * (y - e)], ["1*1", y * (1 - f)]],
            ]
    return data


def payoff(state, neg, pos, mask):
    if state == "PP":
        return (None, 1, neg["P"], pos["P"] - neg["P"])[mask]
    a, b, c = state
    f, s = neg[a], neg[b]
    x, y = pos[b], pos[c]
    g = max(x - f, x * pos[a])
    return (None, 1, f, g, f * s, y * (1 - f), f * (y - s), y * g)[mask]


def linear_system(eq):
    # Exact square linear system with augmented last column.
    A = [list(map(F, row)) for row in eq]
    n = len(A)
    for i in range(n):
        k = next((k for k in range(i, n) if A[k][i]), None)
        if k is None:
            return None
        A[i], A[k] = A[k], A[i]
        p = A[i][i]
        A[i] = [z / p for z in A[i]]
        for k in range(n):
            if k != i and A[k][i]:
                p = A[k][i]
                A[k] = [x - p * y for x, y in zip(A[k], A[i])]
    return [row[-1] for row in A]


def mix(block, beta, mu, neg, pos):
    n = len(block)
    choices = list(permutations(range(n)))
    rows = []
    for mask in range(1, 1 << n):
        row = []
        for order in choices:
            state = "".join(block[i] for i in order)
            idx = sum(1 << j for j, i in enumerate(order) if mask >> i & 1)
            part = F(payoff(state, neg, pos, idx))
            row.append(part * (mu if n == 2 else 1) / beta ** mask.bit_count())
        rows.append(row)
    # Vertices of a probability simplex intersected with target inequalities.
    # Choose a support and enough tight inequalities. The number of orders
    # is bounded by 6. Try this particular order first for reproducibility.
    for k in range(len(choices), 0, -1):
        for support in combinations(range(len(choices)), k):
            for tight in combinations(range(len(rows)), k - 1):
                ans = linear_system(
                    [[1] * k + [1]] + [[rows[i][j] for j in support] + [MARGIN] for i in tight]
                )
                if not ans or min(ans) <= 0:
                    continue

                def valid(w):
                    return (
                        min(w) > 0
                        and sum(w) == 1
                        and min(sum(x * row[j] for j, x in zip(support, w)) for row in rows) >= MARGIN
                    )

                if not valid(ans):
                    continue
                # Short decimal certificate when possible. Rounding is checked.
                den = 10**8
                short = [F(round(x * den), den) for x in ans[:-1]]
                short.append(1 - sum(short))
                if min(short) > 0 and min(
                    sum(x * row[j] for j, x in zip(support, short)) for row in rows
                ) > F(1000009, 1000000):
                    ans = short
                return [["".join(map(str, choices[j])), x] for j, x in zip(support, ans)]
    raise ArithmeticError("no distribution found for " + block)


def generate(executable, target, path=PROFILE, *, recovered=None):
    canonical = PROFILE if recovered is None else PROFILE.with_name("minones-search.json")
    profile = json.loads(path.read_text(), object_pairs_hook=unique_json_object)
    if profile != json.loads(canonical.read_text()) or F(target) != F(1486, 625):
        raise ValueError("minones-v2 requires the base policy and q=1486/625")
    beta = 1 / F(target)
    mu, s, u = search_marked(beta)
    if mu != F(7611, 10000):
        raise ValueError("incompatible marked-pair price")
    yield dict(
        kind="header",
        format="local-proof-v2",
        profile=profile["profile"],
        objective="hamming-budget",
        q=str(F(target)),
        mu=str(mu),
        operations=profile["operations"],
        priority=profile["priority"],
    )
    for name, result in search(executable, profile["cases"], beta, mu).items():
        choices = [result["candidates"][j][0] for j in result["selected"]]
        yield dict(
            kind="cover",
            id=name,
            origin="synthesized",
            actions=choices,
            rows=result["rows"],
            cost=str(F(*result["cost"])),
        )
    if recovered is None:
        yield dict(kind="coupled", origin="manual", actions=profile["coupled"])
    else:
        yield dict(kind="coupled", origin="synthesized", actions=recovered)
    neg, pos = prices(beta, s, u)
    terminal = dict(
        kind="repair",
        negative=neg,
        positive=pos,
        policy=policy(neg, pos),
        orders={b: mix(b, beta, mu, neg, pos) for b in BLOCKS},
        packet=dict(
            lemma="greedy-packet-v1",
            size="ceil(log8(k+2))",
            orders="independent",
            pruning="suffix-maximum",
            margin=F(1000009, 1000000),
        ),
    )
    yield json.loads(json.dumps(terminal, default=str))
    yield dict(kind="root", child="dispatcher")
