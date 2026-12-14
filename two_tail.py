"""Synthesize a concrete two-tail block (research-weighted-two-tails.md).

Each row is a head of signed local variables, a positive integer weight,
and zero or one opaque tail IDs. Each tail is used only once. The result
uses the same representation with new local variables.
"""

from itertools import product


def realize(a, b, c, d, e, x, y):
    """a,b,c are the penalty increases for false D, false E and both."""
    if c < a + b:
        return "<", [([x], a, [d]), ([x], b, [e]), ([-x], c, [])]
    if c == a + b:
        return "=", [([], w, [tail]) for w, tail in ((a, d), (b, e)) if w]
    if not a and not b:
        return ">", [([], c, [d, e])]
    if not a or not b:
        if not a:
            a, d, e = b, e, d
        return ">", [([x], c, [d]), ([-x], c-a, [e]), ([-x], a, [])]
    return ">", [([x], c, [d]), ([y], c, [e]), ([-x], a, []), ([-y], b, []),
                 ([-x, -y], c-a-b, [])]


def synthesize(rows):
    variables = sorted({abs(lit) for row in rows for lit in row["head"]})
    tails = [t for row in rows for t in row["tails"]]
    if len(tails) != 2 or tails[0] == tails[1] or any(len(row["tails"]) > 1 for row in rows):
        raise ValueError("expected two distinct tail positions")
    table = []
    recovery = []
    for mask in range(4):
        live = [r for r in rows if not r["tails"] or mask & (1 << tails.index(r["tails"][0]))]
        best = None
        for signs in product((-1, 1), repeat=len(variables)):
            assignment = [s * v for s, v in zip(signs, variables)]
            cost = sum(r["weight"] for r in live if set(assignment).isdisjoint(r["head"]))
            if best is None or cost < best:
                best = cost
                witness = assignment
        table.append(best)
        recovery.append(witness)
    p = table[0]
    x = max(variables, default=0) + 1
    comparison, terms = realize(*(v-p for v in table[1:]), *tails, x, x+1)
    output = [dict(head=h, weight=w, tails=t) for h, w, t in terms]
    offset = sum(row["weight"] for row in rows) - sum(w for _, w, _ in terms) - p
    return dict(format="weighted-two-tail-v2", objective="maximize-reward", source=rows,
                comparison=comparison, output=output, offset=offset, recovery=recovery)
