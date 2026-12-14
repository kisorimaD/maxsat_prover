# Adapted from weighted_maxsat_np/minones for the components profile.
from collections import Counter
from fractions import Fraction as F
from itertools import product

from minones.components import projection as p

SCOPES = {
    "pair": ("ab",),
    "link": ("ab", "cd", "ace"),
    "triple": ("abc",),
    "wedge": ("ab", "cd", "ef", "acg", "beh"),
    "cycle": ("ab", "cd", "ef", "acg", "beh", "dfi"),
}


def require(ok, *data):
    if not ok:
        raise ValueError(data)


def mask(row):
    return sum(1 << (ord(c) - 97) for c in row)


def coverage(word):
    """Enumerate exactly 2^d pairs of assignment and covered request per d-word."""
    signs = tuple(1 << j for j, s in enumerate(word) if s == "+")
    fixed = sum(signs)
    # A set bit of i requests a fixed position, or sets a free position to true.
    stars = sum(1 << j for j, s in enumerate(word) if s == "*")
    for i in range(1 << len(word)):
        yield fixed | (i & stars), i & ~stars


def allowed(name):
    clauses = SCOPES[name] if name != "exclusive" else ("abc",)
    n = len(set("".join(clauses)))
    return n, [
        x
        for x in range(1 << n)
        if all(x & mask(c) for c in clauses) and (name != "exclusive" or x.bit_count() == 1)
    ]


def table(name, words, den, q):
    n, valid = allowed(name)
    require(
        all(type(v) is int and v > 0 and len(w) == n and set(w) <= set("+-*") for w, v in words.items())
    )
    counts = [0] * (1 << (2 * n))
    for w, v in words.items():
        for t, r in coverage(w):
            counts[(t << n) | r] += v
    needs = [den / q**i for i in range(2 * n + 1)]
    for t in valid:
        for r in range(1 << n):
            require(counts[(t << n) | r] >= needs[t.bit_count() + r.bit_count()], name, t, r)
    return len(valid) * (1 << n), len(words), F(sum(words.values()), den)


def check_projection(q):
    b = 1 / q
    E = b + b * b
    T = b**2 + 2 * b**3 + b**4 + 2 * b**5 + b**6
    require(b <= E and b * b <= T)
    for name, value in ((p.PAIR, E), (p.FULL, T)):
        words = p.weights(name, q)
        require(all(w > 0 for w in words.values()) and sum(words.values()) == value)
        n = 2 if name == p.PAIR else 3
        for t in range(1, 3 if n == 2 else 8):
            for r in range(1 << n):
                found = sum(units for w, units in words.items() if (t, r) in coverage(w))
                require(found >= b ** (t.bit_count() + r.bit_count() + int(n == 3 and t != 7)))
    tau = T + F(3, 2) * (1 - b) * E
    require(tau == p.tau(q) <= 1)
    return tau


def verify(data):
    require(isinstance(data, dict) and set(data) == {"q", "mu", "version", "weights", "den"})
    require(
        type(data["version"]) is int and data["q"] == "230799/100000" and data["mu"] == "100000/130799"
    )
    require(type(data["weights"]) is dict and all(type(t) is dict for t in data["weights"].values()))
    q, m = F(data["q"]), F(data["mu"])
    den = data["den"]
    require(q == F("2.30799") and 1 / (q - 1) == m)
    require(data["version"] == 1 and type(den) is int and 0 < den <= 10**12)
    require(set(data["weights"]) == set(SCOPES) - {"triple"})
    b = 1 / q
    alpha, link = F(".702346"), F(".559306")
    costs = {"pair": alpha, "link": link, "wedge": m**3, "cycle": m**3}
    require(all(b ** sum(len(row) == 2 for row in SCOPES[name]) <= v for name, v in costs.items()))
    stats = {}
    for name, value in costs.items():
        stats[name] = table(name, data["weights"][name], den, q)
        require(stats[name][-1] <= value, name, stats[name], value)
    lo, hi = F(".9534"), F(".98249")
    r = b / m
    a, d = hi - r * (hi - lo), hi - r * r * (hi - lo)
    tau = check_projection(q)
    require(r + b == 1 and b < tau < lo < a < d < hi < 1)
    require(b < alpha < m < 1 and alpha**2 <= link < m * m)
    require(b * lo + b * m * hi == m * a)
    require(b * m * a + b * m**2 * hi == m**2 * d)
    sums = {
        "one": b / m + b,
        "star": b + m**3,
        "shared-two": m + b**2,
        "parallel": 2 * b * (b + b**2) / (m**2 * d),
        "same": (b * m + b**2 + b**4) / m**2,
        "twisted": b / m * (1 + 3 * b**2 / m),
        "separate": b / m * (1 + ((b + b * b) / m) ** 2),
        "isolated": tau / lo,
        "end-alone": (b + alpha**2) / lo,
        "end-live": (b + alpha * m) * hi / lo,
        "two": (b * lo + m * m * d) / hi,
        "three": (b + m * m) * hi,
        "empty": alpha / (m * d),
        "finish-one": b * (1 + alpha) / (m * d),
        "finish-two": link / (m * m * d),
    }
    require(all(x <= 1 for x in sums.values()), sums)
    require(F("2.23511") < p.SMALL_Q < F("2.2352"))
    require(p.tau(F("2.23511")) > 1 >= check_projection(p.SMALL_Q))
    return stats, sums


def neighbourhoods():
    """Exhaust the induced shell D(A,E,F) with deg A=2, deg D=3.

    A cycle gives a path after deleting any edge. Otherwise a connected
    minimum-two component has a 2--3 edge. Outside neighbours matter only
    through their count. When E has an external neighbour Z it cannot be
    adjacent to D, whose entire neighbourhood is already displayed.
    """
    from itertools import combinations

    cases = Counter()
    for e, f in product((2, 3), repeat=2):
        degree = [2, e, f]
        for flags in product((0, 1), repeat=3):
            edges = {pair for pair, flag in zip(combinations(range(3), 2), flags) if flag}
            left = [degree[i] - 1 - sum(i in edge for edge in edges) for i in range(3)]
            if min(left) < 0:
                continue
            if any(degree[i] == degree[j] == 2 for i, j in edges):
                # Remove the adjacent degree-two neighbours. Only D can
                # touch the new pairs. Its remaining degree is 3-2.
                cases["triangle"] += 1
                continue
            # Remove D,E. A survives with at most one neighbour.
            if (1, 2) not in edges:
                # The D contact in F is single, followed by E's external Z.
                require(left[1] >= 1)
                cases["distinct"] += 1
            else:
                i = 1 if e == 3 else 2
                require(degree[i] == 3)
                if (0, i) in edges:
                    require(left[i] == 0)
                    cases["double"] += 1
                else:
                    # First take E's external contact, then D's in F.
                    require(left[i] == 1)
                    cases["adjacent"] += 1
    require(set(cases) == {"triangle", "distinct", "adjacent", "double"})
    return dict(cases)


def verify_counter():
    # Exhaust both half/full adder inputs and both comparator digits on
    # short columns. With fixed inputs unit propagation determines gates.
    from minones.components.sat_leaf import encode

    checked = 0
    for n in range(1, 7):
        for k in range(n):
            enc = encode([(i,) for i in range(1, n + 1)], k)
            require(enc.nvars <= 6 * n + 1 and all(len(c) <= 3 for c in enc.clauses))
            for t in range(1 << n):
                pins = {i + 1 if t >> i & 1 else -i - 1 for i in range(n)}
                for clause in enc.clauses[n:-1]:
                    if pins.intersection(clause):
                        continue
                    rest = [v for v in clause if -v not in pins]
                    if len(rest) == 1:
                        pins.add(rest[0])
                # Some majority inputs become known only later in the gate.
                require(len(pins) == enc.nvars and all(pins.intersection(c) for c in enc.clauses[n:-1]))
                require((enc.clauses[-1][0] in pins) == (t.bit_count() <= k))
                checked += 1
    return checked


def replay(data):
    stats, sums = verify(data)
    total = sum(x[0] for x in stats.values()) + 64
    require(total == 117356)
    q = F(data["q"])
    target = F("2.308")
    # Reserve part of log(target/q) for the exposed depth, leaving
    # strictly positive slack for support enumeration and o(k) leaves.
    depth = 1_000_000
    require(1 + depth * (target / q - 1) > q)  # Bernoulli, no enormous powers
    return dict(
        q=str(target),
        internal=str(q),
        requests=total,
        tables={name: [n, words, str(cost)] for name, (n, words, cost) in stats.items()},
        families={name: str(value) for name, value in sums.items()},
        worst=str(max(sums.values())),
        neighbourhoods=neighbourhoods(),
        counter_checks=verify_counter(),
        depth_bound=depth,
        space="polynomial",
        sat_oracle="external assumption; test DPLL is exponential",
    )
