"""Checked guarded extensions of Weighted Priority, with penalty offsets.

A program describes a specific selector, observation and substitution. At
execution it is tried once. Failure of its applicability, rank or exact
mass test falls through to the independently certified baseline.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product
import json
from math import prod

from priority.solve import BASES, Solver as Baseline, fields, measure_features
from .finite import images, pair_fold, substitute
from .weighted import feature, positions, test


def scenario(parent, children, bases=BASES):
    before = measure_features(parent, bases)
    return tuple(tuple(b-a for a, b in zip(before, measure_features(child, bases))) for _, child in children)


@lru_cache(8192)
def monomial(point, row):
    if len(point) != len(row):
        raise ValueError("wrong number of measure powers")
    return prod(b**p for b, p in zip(point, row))


def cost(point, effects):
    point = tuple(point)
    return sum(monomial(point, tuple(row)) for row in effects)


def choose(tree, rows):
    occ = positions(rows)
    while tree["kind"] == "test":
        scope, name, op, d = tree["test"]
        if scope == "formula":
            yes = test(len(rows), op, d)
        else:
            yes = any(test(feature(rows, occ, abs(x), name), op, d) for x in occ)
        tree = tree["yes" if yes else "no"]
    return tree.get("program")


def centres(rows, by):
    occ, variables = fields(rows)
    if by == "max-degree":
        variables.sort(key=lambda x: -len(occ[x])-len(occ[-x]))
    return variables


def contact(rows, x, site, other):
    places = [c for c, _ in rows if x in c or -x in c]
    if site < len(places):
        tail = [v for v in places[site] if abs(v) != abs(x)]
        if other < len(tail):
            return tail[other]


def matrix(rows, x, y):
    return tuple((int(x in c)-int(-x in c), int(y in c)-int(-y in c))
                 for c, _ in rows if any(abs(v) in (abs(x), abs(y)) for v in c))


def dominates(rows, names, groups):
    guaranteed = []
    for r in range(1 << len(names)):
        true = {v if r >> j & 1 else -v for j, v in enumerate(names)}
        guaranteed.append({i for i, (c, _) in enumerate(rows) if not true.isdisjoint(c)})
    return all(any(old <= guaranteed[t] for g in groups for t in g) for old in guaranteed)


def table(rows, x, bound):
    """Eliminate one pivot by its minimum loss at every boundary valuation."""
    block = [(c, w) for c, w in rows if x in c or -x in c]
    ports = sorted({abs(l) for c, _ in block for l in c} - {abs(x)})
    if len(ports) > bound:
        return
    costs = []
    for literals in product(*[(-v, v) for v in ports]):
        costs.append(min(sum(w for c, w in block if side not in c and set(literals).isdisjoint(c))
                         for side in (-x, x)))
    paid = min(costs)
    residual = [(c, w) for c, w in rows if x not in c and -x not in c]

    def compress(values, prefix):
        if min(values) == max(values):
            if values[0] > paid:
                # The clause is false exactly on this prefix.
                residual.append((tuple(prefix), values[0]-paid))
            return
        half = len(values)//2
        v = ports[len(prefix)]
        compress(values[:half], [*prefix, v])
        compress(values[half:], [*prefix, -v])

    compress(costs, [])
    return [(paid, tuple(residual))]


def alternatives(rows, program):
    """Return raw penalty transitions or fail the guard. No search here."""
    variables = centres(rows, program["by"])
    if program["index"] >= len(variables):
        return
    x = variables[program["index"]]
    op = program["op"]
    names = [x]
    groups = [[1], [0]]
    if op == "table":
        return table(rows, x, program["boundary"])
    if op == "unit-dominance":
        truth = x*program["sign"]
        gain = sum(w for c, w in rows if c == (truth,))
        if gain < sum(w for c, w in rows if -truth in c):
            return
        groups = [[int(truth == x)]]
    elif op != "assign-both":
        y = contact(rows, x, program["site"], program["other"])
        if y is None:
            return
        names.append(y)
        if op == "neighbour":
            names = [y]
        elif op == "minority":
            rare = [c for c, _ in rows if -x in c]
            if len(rare) != 1 or y not in rare[0]:
                return
            groups = [[1, 3], [0]]
        elif op == "group-cover":
            groups = program["groups"]
            if not dominates(rows, names, groups):
                return
        elif op == "fold":
            if [list(r) for r in matrix(rows, x, y)] != program["matrix"]:
                return
            shift, raw, _, _ = pair_fold(rows, names, program["groups"])
            offset, child = substitute(raw, {})
            lost = sum(w for _, w in rows)-shift-offset-sum(w for _, w in child)
            return [(lost, child)]
        else:
            raise ValueError("unrecognized guarded action")
    result = []
    for group in groups:
        gain, child = substitute(rows, images(group, names))
        # Total input weight = constant reward + residual weight + fixed loss.
        lost = sum(w for _, w in rows)-gain-sum(w for _, w in child)
        result.append((lost, child))
    return result


def apply(rows, program, cleanup, *, record=False):
    variants = alternatives(rows, program)
    if not variants:
        return None
    children, evidence = [], []
    for offset, raw in variants:
        paid, residual, trace = cleanup(raw)
        if len(residual) >= len(rows):
            return None
        child = None
        if "then" in program:
            follow = apply(residual, program["then"], cleanup, record=record)
            if follow is None:
                return None
            more, child = follow
            children.extend((offset+paid+v, g) for v, g in more)
        else:
            children.append((offset+paid, residual))
        if record:
            evidence.append(dict(offset=offset, cleanup=trace, continuation=child))
    return children, evidence


def coefficients(header):
    keys = "qABCUVDE"[:len(header["bases"])]
    if len(keys) < 6 or set(keys) != set(header["bases"]):
        raise ValueError("unexpected Priority coefficients")
    return tuple(Fraction(*header["bases"][k]) for k in keys)


class Solver(Baseline):
    def __init__(self, tree, trace=None):
        header = tree["control"][0]
        self.extension = tree["extension"]
        super().__init__(trace, bases=coefficients(tree.get("short", header)), policy=header["policy"],
                         contact_order=tree["order"],
                         five_order=tree.get("short", {}).get("selection", {}).get("order", ()))
        if trace is None:
            # Self-reduction can revisit identical normalized subproblems.
            # Only the scalar minimum is reused. Keep every call in traces
            # and in the proof of the mass inequality.
            self.visit = lru_cache(maxsize=4096)(self.visit)

    def assignment(self, rows):
        # The cleanup worker uses signed 32-bit literals. Preserve the order
        # of IDs (including all selector tie breaks) when compacting a sparse
        # input, reserving room for fresh fold selectors.
        if self.trace is None:
            self.visit.cache_clear()
        rows = tuple(rows)
        variables = sorted({abs(lit) for c, _ in rows for lit in c})
        if not variables or variables[-1]+2*len(rows) < 2**31:
            return super().assignment(rows)
        if any(type(x) is not int or not x for c, _ in rows for x in c):
            raise ValueError("invalid input literal")
        rank = {v: i for i, v in enumerate(variables, 1)}
        dense = tuple((tuple(rank[abs(x)] * (1 if x > 0 else -1) for x in c), w) for c, w in rows)
        if self.trace:
            print(json.dumps(dict(event="rename", original_by_rank=variables)), file=self.trace)
        penalty, chosen = super().assignment(dense)
        return penalty, [variables[v-1] for v in chosen]

    def step(self, f, *, observation=None):
        program = choose(self.extension, f)
        if program is not None:
            def cleanup(raw):
                paid, child = self.clean(raw)
                return paid, child, None
            trial = apply(f, program, cleanup)
            if trial is not None:
                children = trial[0]
                effects = scenario(f, children, self.bases)
                ratio = cost(self.bases, effects)
                if self.trace:
                    print(json.dumps(dict(event="guard", program=program, accepted=ratio <= 1, cost=str(ratio),
                                          effects=effects, offsets=[v for v, _ in children])),
                          file=self.trace)
                if ratio <= 1:
                    if observation is not None:
                        observation.update(program=program, effects=effects)
                    return "synthesized/"+program["op"], children
            elif self.trace:
                print(json.dumps(dict(event="guard", program=program, accepted=False,
                                      reason="applicability or progress")), file=self.trace)
        return super().step(f, observation=observation)
