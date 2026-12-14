# Adapted from weighted_maxsat_np/minones for the components profile.
from __future__ import annotations

import sys
from dataclasses import dataclass

from .. import solve as base


@dataclass(frozen=True)
class Encoding:
    names: tuple[int, ...]
    nvars: int
    clauses: tuple[tuple[int, ...], ...]

    def dimacs(self):
        yield "c input positions 1..d map to original variable names in order"
        yield "c names " + " ".join(map(str, self.names))
        yield f"p cnf {self.nvars} {len(self.clauses)}"
        for clause in self.clauses:
            yield " ".join(map(str, (*clause, 0)))


def encode(formula, k):
    """Map all occurring input variables to an initial segment before adding gates."""
    if type(k) is not int:
        raise ValueError("the budget must be integral")
    f = base.clean(formula)
    names = tuple(sorted({abs(lit) for c in f for lit in c}))
    index = {x: i + 1 for i, x in enumerate(names)}
    n = len(names)
    out = [tuple(index[x] if x > 0 else -index[-x] for x in c) for c in f]
    if k < 0:
        out.append(())
    if k < 0 or k >= n:
        return Encoding(names, n, tuple(out))

    last = n

    def fresh():
        nonlocal last
        last += 1
        return last

    def xor(x, y):
        z = fresh()
        out.extend(((x, y, -z), (-x, -y, -z), (x, -y, z), (-x, y, z)))
        return z

    def both(x, y):
        z = fresh()
        out.extend(((-x, -y, z), (x, -z), (y, -z)))
        return z

    def majority(x, y, z):
        c = fresh()
        for a, b in ((x, y), (x, z), (y, z)):
            out.extend(((-a, -b, c), (a, b, -c)))
        return c

    # A full adder removes two bits from the current column. At most one
    # half adder ends each column. The next size is floor(current_size / 2).
    column = list(range(1, n + 1))
    ok = fresh()
    out.append((ok,))
    while column:
        carries = []
        while len(column) >= 3:
            a, b, c = column.pop(), column.pop(), column.pop()
            column.append(xor(xor(a, b), c))
            carries.append(majority(a, b, c))
        if len(column) == 2:
            a, b = column
            bit = xor(a, b)
            carries.append(both(a, b))
        else:
            (bit,) = column
        # Compare from least to most significant. A strictly smaller
        # current bit overrides the decision on the lower bits.
        ok = -both(bit, -ok) if k & 1 else both(-bit, ok)
        k >>= 1
        column = carries
    out.append((ok,))
    return Encoding(names, last, tuple(out))


def tiny_sat(n, clauses):
    """Basic exact DPLL for tests. This is exponential in n in the worst case."""
    sys.setrecursionlimit(max(sys.getrecursionlimit(), n + 200))

    def condition(rows, x):
        return tuple(tuple(y for y in c if y != -x) for c in rows if x not in c)

    def search(rows):
        while rows:
            c = min(rows, key=len)
            if not c:
                return False
            if len(c) > 1:
                return search(condition(rows, c[0])) or search(condition(rows, -c[0]))
            rows = condition(rows, c[0])
        return True

    return search(clauses)


def solve(formula, k, *, sat=tiny_sat):
    """Use at most one decision call per original variable plus the initial call."""
    f = base.clean(formula)
    e = encode(f, k)

    def query(rows):
        reply = sat(e.nvars, rows)
        if type(reply) is not bool:
            raise TypeError("SAT backend must return a Boolean decision")
        return reply

    rows = e.clauses
    if not query(rows):
        return None
    chosen = set()
    for i, name in enumerate(e.names, 1):
        if query(rows + ((-i,),)):
            rows += ((-i,),)
        else:
            chosen.add(name)
            rows += ((i,),)
    if len(chosen) > k or not base.satisfied(f, chosen):
        raise ValueError("inconsistent decisions from the SAT backend")
    return frozenset(chosen)
