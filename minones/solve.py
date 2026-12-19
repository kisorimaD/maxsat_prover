"""Min-Ones solver adapted from weighted_maxsat_np/minones/solve.py.

All strategies, repair shares and supported orders come from the supplied
verified proof. The solver uses the full logarithmic packet size.
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from math import prod
from pathlib import Path

from verifier.v2 import MINONES_PROFILE, verify
from verifier.v2.repair import terminal, validate_blocks

ONE = F(1)


def require(ok, *data):
    if not ok:
        raise AssertionError(data)


def clean(formula):
    """Deduplicate without keeping tautologies. An empty clause signals failure."""
    result = set()
    for c in formula:
        c = frozenset(c)
        if any(type(v) is not int or v == 0 for v in c):
            raise ValueError("expected nonzero integer literals")
        if any(-x in c for x in c):
            continue
        if len(c) > 3:
            raise ValueError("not a 3-CNF")
        result.add(c)
    return tuple(sorted(tuple(sorted(c)) for c in result))


def restrict(formula, on, off):
    """Condition a residual formula on two disjoint sets of variables."""
    true = set(on) | {-v for v in off}
    false = {-v for v in true}
    return tuple(sorted({tuple(v for v in c if v not in false) for c in formula if true.isdisjoint(c)}))


def satisfied(formula, ones):
    return all(any((abs(x) in ones) == (x > 0) for x in c) for c in formula)


def read_cnf(path):
    header = None
    clauses, row = [], []
    for line in Path(path).read_text().splitlines():
        parts = line.split()
        if not parts or parts[0] == "c":
            continue
        if parts[0] == "p":
            if header or len(parts) != 4 or parts[1] != "cnf":
                raise ValueError("expected p cnf NUM_VARS NUM_CLAUSES")
            header = tuple(map(int, parts[2:]))
            continue
        for x in map(int, parts):
            if x:
                row.append(x)
            else:
                clauses.append(row)
                row = []
    if (
        row
        or not header
        or header[0] < 0
        or len(clauses) != header[1]
        or any(abs(v) > header[0] for c in clauses for v in c)
    ):
        raise ValueError("invalid DIMACS file")
    return clauses


class Solver:
    def __init__(self, path, *, coupled=None):
        lines = Path(path).read_bytes().splitlines()
        verify(lines, MINONES_PROFILE)
        header, *nodes = map(json.loads, lines)
        self.q = F(header["q"])
        self.beta = 1 / self.q
        self.mu = F(header["mu"])
        self.dispatch = {n["id"]: n["actions"] for n in nodes if n["kind"] == "cover"}
        self.dispatch["coupled"] = nodes[-3]["actions"]
        self.coupled = None
        self.coupled_verification = {}
        if coupled is not None:
            from synthesis.coupled import load
            self.coupled = load(coupled, self.q, self.mu, self.coupled_verification)
        doc = nodes[-2]
        self.policy = doc["policy"]
        self.orders = doc["orders"]
        self.pos = {k: F(x) for k, x in doc["positive"].items()}
        _, self.price = terminal(doc, self.beta, self.mu)
        self.packet_cover = lru_cache(maxsize=32)(self.packet_cover)
        self.local_scores = lru_cache(None)(self.local_scores)

    def row_score(self, state, mask):
        row = "".join(str((mask >> j) & 1) for j in range(len(state)))
        return self.price[state][row]

    def order_options(self, block):
        return tuple(tuple(map(int, o)) for o, prob in self.orders[block])

    def instantiate(self, rule, names, guard=None):
        """Apply the synthesized local cover after renaming template variables."""
        result = []
        actions = (self.coupled(names) if rule == "coupled" and self.coupled is not None
                   else self.dispatch[rule])
        for pins, added in actions:
            on = {names[x - 1] for x in pins if x > 0}
            off = {names[-x - 1] for x in pins if x < 0}
            if guard is not None:
                on.add(guard)
            pairs = tuple(tuple(sorted((names[i - 1], names[j - 1]))) for i, j in added)
            result.append((on, off, pairs, rule))
        return result

    def split_triples(self, formula, pairs):
        """Return possible branches or a tuple of (role word, variable names)."""
        triples = [c for c in formula if len(c) == 3 and c[0] > 0]
        mates = {x: y for c in pairs for x, y in permutations(c)}
        triples = [c for c in triples if all(mates.get(v) not in c for v in c)]
        # Priority is essential. An h=1 case adding a new mark may not run
        # while an unprocessed h=2 case exists.
        touched = {c: [v for v in c if v in mates] for c in triples}
        require(not any(len(t) == 3 for t in touched.values()), "third distinct mark")
        for h in (2, 1):
            for c, hit in touched.items():
                if len(hit) == h:
                    names = hit + [v for v in c if v not in mates] + [mates[x] for x in hit]
                    return self.instantiate("marked-" + str(h), names), None
        seen = {}
        for c in triples:
            for x in c:
                if x not in seen:
                    seen[x] = c
                    continue
                d = seen[x]
                shared = sorted(set(c) & set(d))
                names = shared + sorted(set(d) - set(c)) + sorted(set(c) - set(d))
                return self.instantiate("overlap-" + str(len(shared)), names), None

        witnesses = [c for c in formula if len(c) == 3 and c[0] < 0 < c[1]]
        trigger = {-v: (x, y) for v, x, y in witnesses if not (x in mates and y in mates)}
        light = {}
        for c in triples:
            t = next((v for v in c if v not in trigger), None)
            if t is not None:
                light[t] = tuple(v for v in c if v != t)
                continue
            branches = []
            for v in c:
                x, y = trigger[v]
                if x not in mates and y not in mates:
                    branches.extend(self.instantiate("trigger-free", (x, y), v))
                    continue
                if y in mates:
                    x, y = y, x
                branches.extend(self.instantiate("trigger-marked", (x, y, mates[x]), v))
            return branches, None

        special = set(light) | set(mates)
        strong = {-v: (x, y) for v, x, y in witnesses if x not in special and y not in special}
        critical = {}
        blocks = [("PP", edge) for edge in sorted(pairs)]
        for t, (x, y) in light.items():
            if x in strong and y in strong:
                critical[t] = (x, y)
                blocks.append(("CHH", (t, x, y)))
            else:
                if y in strong:
                    x, y = y, x
                require(y not in strong)
                blocks.append(("LHM", (t, x, y)))

        for c in formula:
            if len(c) != 3 or not (c[1] < 0 < c[2]):
                continue
            a, b, z = -c[0], -c[1], c[2]
            if a not in critical or b not in critical or z in mates:
                continue
            names = [a, *critical[a], b, *critical[b], z]
            for head in [*critical[a], *critical[b]]:
                names.extend(strong[head])
            return self.instantiate("coupled", names), None
        return None, tuple(blocks)

    def local_scores(self, block, order):
        """R for all nonempty named target masks and one block order."""
        mult = self.mu if block == "PP" else ONE
        state = "".join(block[i] for i in order)

        def score(mask):
            perm = sum(1 << i for i, v in enumerate(order) if mask & (1 << v))
            return mult * self.row_score(state, perm) / self.beta ** mask.bit_count()

        return tuple(score(m) for m in range(1, 1 << len(block)))

    def packet_cover(self, types):
        """Exact weighted greedy cover on a packet. Members are (order tuple, price)."""
        candidates = []
        for orders in product(*(self.order_options(s) for s in types)):
            cols = [self.local_scores(s, o) for s, o in zip(types, orders)]
            by_value = {}
            for j, parts in enumerate(product(*cols)):
                z = prod(parts)
                by_value[z] = by_value.get(z, 0) | 1 << j
            bits = 0
            for z in sorted(by_value, reverse=True):
                bits |= by_value[z]
                candidates.append((bits, z, orders))
        todo = (1 << prod((1 << len(s)) - 1 for s in types)) - 1
        chosen = []
        while todo:
            bits, z, orders = max(candidates, key=lambda x: (x[0] & todo).bit_count() * x[1])
            if not bits & todo:
                raise AssertionError("an uncovered target")
            todo &= ~bits
            chosen.append((orders, 1 / z))
        return tuple(chosen)

    def launches(self, blocks, k, r, stats):
        # ceil(log8(k+2)), a smaller logarithmic packet for the greedy cover.
        b = ((k + 1).bit_length() + 2) // 3
        packets = [blocks[i : i + b] for i in range(0, len(blocks), b)]
        covers = [self.packet_cover(tuple(t for t, row in packet)) for packet in packets]
        # Avoid traversing an exponential number of products with L < 1.
        suffix = [ONE] * (len(covers) + 1)
        for i in reversed(range(len(covers))):
            suffix[i] = suffix[i + 1] * max(price for _, price in covers[i])

        def generate(i, budget, state):
            if budget * suffix[i] < 1:
                stats["skip-prefix"] += 1
                return
            if i == len(covers):
                stats["launch"] += 1
                yield state, budget
                return
            for orders, price in covers[i]:
                ordered = tuple(
                    tuple(row[j] for j in perm) for (t, row), perm in zip(packets[i], orders)
                )
                yield from generate(i + 1, budget * price, state + ordered)

        yield from generate(0, self.q**k * self.mu**r, ())

    def moves(self, literal, active, fixed, ones, roles):
        """Transitions for one false literal.

        The return entries are (branch share, next active blocks, fixed variables,
        fixed ones). A variable neither fixed nor active is a free zero.
        """
        v = abs(literal)
        if v in fixed:
            return
        row = next((row for row in active if v in row), None)
        if row is None:
            require(literal > 0, "unexpected negative request")
            yield self.pos.get(roles.get(v), self.beta), active, fixed | {v}, ones | {v}
            return
        rest = tuple(c for c in active if c != row)
        kind = "".join(roles[x] for x in row)
        j = row.index(v)
        require((j == 0) == (literal < 0), "request already satisfied")
        for move, share in self.policy[kind][j]:
            if move == "0P":
                yield F(share), rest + (row[1:],), fixed | {row[0]}, ones
                continue
            pins = {x for x, value in zip(row, move) if value != "*"}
            high = {x for x, value in zip(row, move) if value == "1"}
            yield F(share), rest, fixed | pins, ones | high

    def repair(self, formula, k, budget, active, fixed, ones, roles, stats):
        stats["repair"] += 1
        if budget < 1 or len(ones) + len(active) > k:
            stats["cut"] += 1
            return None
        current = ones | {row[0] for row in active}
        violated = next((c for c in formula if not satisfied((c,), current)), None)
        if violated is None:
            return current
        alternatives = [
            step for literal in violated for step in self.moves(literal, active, fixed, ones, roles)
        ]
        require(sum(step[0] for step in alternatives) <= 1, violated, roles, active)
        for share, child, pins, high in alternatives:
            result = self.repair(formula, k, budget * share, child, pins, high, roles, stats)
            if result is not None:
                return result
        return None

    def solve(self, formula, k, stats=None):
        """Return the set of true variables of a feasible assignment, or None."""
        if stats is None:
            stats = Counter()
        if type(k) is not int:
            raise ValueError("expected an integer budget")
        formula = clean(formula)
        variables = {abs(v) for c in formula for v in c}
        k = min(k, len(variables))
        sys.setrecursionlimit(max(sys.getrecursionlimit(), 5 * len(variables) + 200))

        def visit(f, k, pairs):
            stats["visit"] += 1
            if k < len(pairs) or () in f:
                return None
            branches, blocks = self.split_triples(f, pairs)
            if branches is None:
                stats["terminal"] += 1
                if len(blocks) > k:
                    return None
                roles = validate_blocks(f, pairs, blocks)
                stats.update("blocks-" + t for t, row in blocks)
                for active, budget in self.launches(blocks, k, len(pairs), stats):
                    result = self.repair(f, k, budget, active, set(), set(), roles, stats)
                    if result is not None:
                        return result
                return None
            stats[branches[0][3]] += 1
            total = F()
            for on, off, new, _ in branches:
                loss = sum(not (on | off).isdisjoint(c) for c in pairs)
                total += self.beta ** len(on) * self.mu ** (len(new) - loss)
            require(total <= 1, branches, total)
            for on, off, new, _ in branches:
                require(on.isdisjoint(off) and (on or off or new), "invalid branch")
                pinned = on | off
                pending = {c for c in pairs if pinned.isdisjoint(c)}
                require(all(on.intersection(c) for c in pairs - pending), "broken mark")
                require(pending.isdisjoint(new) and len(new) == len(set(new)), "repeated mark")
                pending.update(new)
                child = restrict(f + tuple(new), on, off)
                require(pending.issubset(child))
                require(2 * len(pending) == len(set().union(*pending)))
                result = visit(child, k - len(on), pending)
                if result is not None:
                    return result | on
            return None

        answer = visit(formula, k, set())
        require(answer is None or (len(answer) <= k and satisfied(formula, answer)), "invalid solution")
        return answer


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("k", type=int)
    parser.add_argument("--coupled", type=Path, help="override the coupled rule with a verified v3 tree")
    parser.add_argument("--report", type=Path, help="record verification and execution resources separately")
    args = parser.parse_args()
    if args.report and any(p and args.report.resolve() == p.resolve()
                           for p in (args.proof, args.cnf, args.coupled)):
        parser.error("report must be separate from inputs")
    start = time.monotonic()
    solver = Solver(args.proof, coupled=args.coupled)
    loaded = time.monotonic()
    stats = Counter()
    answer = solver.solve(read_cnf(args.cnf), args.k, stats)
    result = None if answer is None else dict(true=sorted(answer), remaining=args.k - len(answer))
    if args.report:
        from synthesis.io import peak_kib, save
        save(args.report, dict(answer=result, k=args.k, stats=stats, load_seconds=loaded-start,
                               coupled=solver.coupled_verification, seconds=time.monotonic()-loaded,
                               peak_kib=peak_kib()))
    print(json.dumps(result))
