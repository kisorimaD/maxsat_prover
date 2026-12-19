"""Concrete interpreter for weighted-priority-v2. All costs are penalties."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product, combinations
import json
from pathlib import Path
import subprocess
import sys

from .generate import ROOT, POLICY
from verifier.v2.weighted_state import replay, restore

BASES = tuple(map(Fraction, ("1.30275", ".928115", ".983026", ".986330", ".983269", ".994559")))


def fields(formula):
    occ = defaultdict(list)
    for i, (row, _) in enumerate(formula):
        for v in row:
            occ[v].append(i)
    order = [x if len(occ[x]) >= len(occ[-x]) else -x for x in sorted(set(map(abs, occ)))]
    return occ, order


def features(formula):
    occ, order = fields(formula)
    degree = {abs(v): len(occ[v])+len(occ[-v]) for v in order}
    freq = Counter(degree.values())
    u = sum(degree[abs(row[0])] == 3 or (degree[abs(row[0])] == 4 and len(occ[row[0]]) >= 2)
            for row, w in formula if len(row) == 1)
    if max(freq, default=0) >= 5:
        return len(formula), 0, 2*freq[3]+freq[4], 0, 0, u
    return len(formula), freq[3], freq[4], int(freq[3] != 0), u, 0


def measure_features(formula, bases):
    vector = features(formula)
    if len(bases) in (7, 8):
        vector = (*vector, sum(1 <= len(c) <= 2 for c, _ in formula))
    if len(bases) == 8:
        occ, order = fields(formula)
        degree = {abs(x): len(occ[x])+len(occ[-x]) for x in order}
        marked = 0
        if max(degree.values(), default=0) == 5:
            marked = sum(degree[abs(c[0])] == 5 and len(occ[c[0]]) > 1 for c, _ in formula if len(c) == 1)
        return (*vector, min(2, marked))
    if len(bases) != len(vector):
        raise ValueError("wrong number of measure coefficients")
    return vector


def mass(formula, bases=BASES):
    value = Fraction(1)
    for x, p in zip(bases, measure_features(formula, bases)):
        value *= x**p
    return value


def restrict(formula, truths):
    fixed = set(truths)
    if any(-x in fixed for x in fixed):
        raise ValueError("contradictory branch")
    return tuple((tuple(v for v in row if -v not in fixed), w)
                 for row, w in formula if fixed.isdisjoint(row))


def tiny(formula):
    # Clause masks also work before the matching invariant is established.
    occ, vs = fields(formula)
    masks = {0}
    for v in vs:
        gains = [sum(1 << i for i in occ[x]) for x in (v, -v)]
        masks = {m | g for m in masks for g in gains}
    return min(sum(w for i, (_, w) in enumerate(formula) if not m >> i & 1) for m in masks)


def parts(f, occ):
    used = set()
    for i in range(len(f)):
        if i in used:
            continue
        queue = [i]
        used.add(i)
        seen = set()
        for j in queue:
            for v in map(abs, f[j][0]):
                if v not in seen:
                    seen.add(v)
                    for k in occ[v] + occ[-v]:
                        if k not in used:
                            queue.append(k)
                            used.add(k)
        yield tuple(f[k] for k in queue)


def pair_reduce(f, x, y, side):
    block = [f[i] for i in sorted(side)]
    out = [c for i, c in enumerate(f) if i not in side]
    supports = {frozenset(i for i, (row, _) in enumerate(block) if a not in row and b not in row)
                for a, b in product((x, -x), (y, -y))}
    opts = sorted((s for s in supports if not any(t < s for t in supports)), key=lambda s: (len(s), sorted(s)))
    if opts[0]:
        tails = [tuple(z for z in row if abs(z) not in (abs(x), abs(y))) for row, _ in block]
        singles = [next(iter(s)) for s in opts if len(s) == 1]
        joined = tuple(z for i in singles for z in tails[i])
        weight = min(block[i][1] for i in singles)
        if len(opts[-1]) == 2:
            # Both original variables are local. Recycle the now free name x.
            out.append(((x,) + joined, weight))
            out.extend(((-x,) + tails[i], block[i][1]) for i in sorted(opts[-1]))
        else:
            out.append((joined, weight))
    return "pair-" + "".join(str(len(s)) for s in opts), tuple(out)


def port_reduce(f, side, bd):
    local = [f[i] for i in side]
    outer = [c for i, c in enumerate(f) if i not in side]
    costs = {truth: tiny(restrict(local, truth)) for truth in product(*[(-v, v) for v in bd])}
    common = min(costs.values())
    for truth, w in costs.items():
        if w > common:
            outer.append((tuple(-z for z in truth), w-common))
    return common, tuple(outer)


def binary(f, bases=BASES):
    graph = defaultdict(set)
    for (a, b), _ in f:
        graph[abs(a)].add(abs(b))
        graph[abs(b)].add(abs(a))
    side = set()
    while True:
        bad = next((v for v, ns in graph.items()
                    if sum((v in side) == (w in side) for w in ns) > 2), None)
        if bad is None:
            break
        side.symmetric_difference_update({bad})
    small = sorted(min(side, graph.keys() - side, key=len))
    if 2**len(small) > mass(f, bases):
        raise ValueError("binary partition exceeds the parent potential")

    def paths(rows):
        value = sum(w for row, w in rows if not row)
        rows = [(c, w) for c, w in rows if c]
        while rows:
            x = abs(rows[0][0][0])
            block = [(c, w) for c, w in rows if x in c or -x in c]
            rows = [(c, w) for c, w in rows if x not in c and -x not in c]
            ns = sorted({abs(l) for c, w in block for l in c} - {x})
            if len(ns) > 2:
                raise ValueError("invalid binary partition")
            for signs in product(*[(u, -u) for u in ns]):
                pay = min(sum(w for c, w in block if v not in c and set(signs).isdisjoint(c))
                          for v in (x, -x))
                if not ns:
                    value += pay
                elif pay:
                    rows.append((tuple(-z for z in signs), pay))
        return value

    return min(paths(restrict(f, truth)) for truth in product(*[(v, -v) for v in small]))


def cover(penalties, edges):
    triples = [e for e, w in edges if len(e) == 3]
    if not triples:
        import networkx as nx
        best = dict(penalties)
        for e, w in edges:
            for i in e:
                best[i] = min(best[i], w)
        graph = nx.Graph()
        for e, w in edges:
            if len(e) == 2:
                i, j = e
                saving = best[i]+best[j]-w
                if saving > graph.get_edge_data(i, j, {}).get("weight", 0):
                    graph.add_edge(i, j, weight=saving)
        return sum(best.values()) - sum(graph[i][j]["weight"] for i, j in nx.max_weight_matching(graph))
    v = next(iter(triples[0]))
    incident = {i for i, (e, w) in enumerate(edges) if v in e and len(e) == 3}

    remaining = set().union(*(e for e in triples if v not in e))
    private = any(e.isdisjoint(remaining) for e in triples if v in e)
    phi = len(triples) + len(set().union(*triples))

    def choose(i):
        taken, cost = (frozenset(), 0) if i is None else edges[i]
        removed = incident if i is None else {i}
        child = [(e-taken, w) for j, (e, w) in enumerate(edges) if j not in removed and e-taken]
        surviving = [e for e, w in child if len(e) == 3]
        drop = phi - len(surviving) - len(set().union(*surviving))
        minimum = len(incident) + (3 if private else 1 if i is None else 4)
        if drop < minimum:
            raise ValueError("insufficient cover potential drop")
        return cost + cover({u: w for u, w in penalties.items() if u not in taken}, child)
    return min(choose(i) for i in [None, *incident])


class Solver:
    def __init__(self, trace=None, *, probe=False, bases=BASES, policy=None, contact_order=(1, 2),
                 five_order=()):
        self.probe=probe
        self.bases = bases
        self.five_order = tuple(five_order)
        expected = ["collision", "ordinary", "unit"] if len(bases) == 8 else []
        if sorted(self.five_order) != expected:
            raise ValueError("invalid order of degree-five centres")
        self.contact_order = tuple(contact_order)
        if sorted(self.contact_order) != [1, 2]:
            raise ValueError("invalid contact order")
        if policy is None:
            policy = json.loads(POLICY.read_text())
        self.graph = {name: (predicate, yes, no)
                      for name, scope, predicate, tie, yes, no in policy["nodes"]}
        self.trace = trace

    def __enter__(self):
        self.worker = subprocess.Popen([ROOT / "maxsat_prover", "priority-clean"], text=True,
                                       stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        return self

    def __exit__(self, *exc):
        self.worker.stdin.close()
        self.worker.stdout.close()
        self.worker.wait()

    def clean(self, rows, first=()):
        tokens = [len(rows), len(first), *first]
        for c, w in rows:
            if type(w) is not int or w <= 0 or any(type(v) is not int or not 0 < abs(v) < 2**31 for v in c):
                raise ValueError("bad concrete clause")
            tokens.extend((w, *c, 0))
        print(*tokens, file=self.worker.stdin, flush=True)
        self.last = data = json.loads(self.worker.stdout.readline())
        f = tuple((tuple(c["literals"]), int(c["weight"]["integer"])) for c in data["formula"]["clauses"])
        if list(features(f)) != data["features"]:
            raise ValueError(f"feature mismatch {data}")
        if self.trace:
            replay(rows, data)
            print(json.dumps(dict(source=rows, first=first, cleanup=data)), file=self.trace)
        return data["penalty"], f

    def step(self, f, *, observation=None):
        """Optionally record the dispatch path and signed branch assignments."""
        if observation is not None:
            observation["path"] = []
        occ, vs = fields(f)
        groups = list(parts(f, occ))
        slots = {abs(x): set(occ[x]+occ[-x]) for x in vs}
        deg = {v: len(s) for v, s in slots.items()}
        top = max(deg.values(), default=0)
        fours = [x for x in vs if deg[abs(x)] == 4]
        balanced = [x for x in fours if len(occ[x]) == 2]

        def single(x):
            return len(occ[-x]) == 1 and len(f[occ[-x][0]][0]) == 1

        def other(i, x):
            return next((v for v in f[i][0] if v != x), None)

        def unit_free(x):
            return all(len(f[i][0]) > 1 for i in slots[abs(x)])

        def five_rank(x):
            if single(x):
                return 3
            if not unit_free(x):
                return self.five_order.index("unit")
            if len(occ[-x]) == 2:
                for sign in (x, -x):
                    neighbours = {other(i, sign) for i in occ[sign] if len(f[i][0]) == 2}
                    if any(-y in neighbours for y in neighbours):
                        return self.five_order.index("collision")
            return self.five_order.index("ordinary")

        def touch(x):
            return Counter(abs(z) for i in occ[x] for z in f[i][0] if deg[abs(z)] == 3)

        def branch(name, x, left=(), right=(), extra=()):
            if observation is not None:
                observation["assignments"] = [[x], [-x, *extra]]
            return name, [self.clean(restrict(f, [x]), left), self.clean(restrict(f, [-x, *extra]), right)]

        def rare(x):
            return other(occ[-x][0], -x)

        def hit(binary_only):
            singular = {abs(v) for v in fours if single(v)}
            return next((h for h in balanced for i in slots[abs(h)]
                         if (not binary_only or len(f[i][0]) == 2)
                         and any(abs(z) in singular for z in f[i][0])), None)

        node = "root"
        while node in self.graph:
            test, yes, no = self.graph[node]
            if test == "m<=6":
                ok = len(f) <= 6
            elif test == "components>1":
                ok = len(groups) > 1
            elif test == "union<=4":
                pair = next(((a, b) for a, b in combinations((v for v in vs if deg[abs(v)] <= 4), 2)
                             if len(slots[abs(a)] | slots[abs(b)]) <= 4), None)
                ok = pair is not None
            elif test == "degree>=6":
                ok = top >= 6
                x = next(v for v in vs if deg[abs(v)] == top)
            elif test == "degree=5":
                ok = top == 5
                if ok:
                    rank = five_rank if len(self.bases) == 8 else single
                    x = min((v for v in vs if deg[abs(v)] == 5), key=rank)
            elif test == "rare-nonunit":
                ok = len(occ[-x]) == 1 and not single(x)
            elif test == "all-guarded":
                guard = next((i for i in occ[x] for z in f[i][0] if z != x and slots[abs(z)] <= set(occ[x])), None)
                ok = guard is not None
            elif test == "rare-unit":
                ok = single(x)
            elif test == "degree=4&rare-nonunit":
                x = next((h for h in fours if len(occ[h]) == 3 and not single(h)), None)
                ok = x is not None
            elif test == "no-fours":
                ok = not fours
            elif test == "non-singleton":
                active = [v for v in vs if not single(v)]
                ok = bool(active)
                if ok:
                    x = next((v for v in active if unit_free(v)), active[0])
                    y = rare(x)
                    if len(occ[y]) == 2 and unit_free(y):
                        x = y
            elif test == "no-threes":
                ok = len(fours) == len(vs)
            elif test == "signs=2,2":
                ok = bool(balanced)
            elif test == "signs=2,2&width!=2":
                x = next((h for h in balanced if any(len(f[i][0]) != 2 for i in slots[abs(h)])), None)
                ok = x is not None
            elif test in ("signs=2,2&touch-singleton", "signs=2,2&binary-singleton"):
                x = hit(test.endswith("binary-singleton"))
                ok = x is not None
            elif test == "signs=2,2&touch-three":
                x = next((v for h in balanced for v in (h, -h) if touch(v)), None)
                ok = x is not None
            elif test == "hits=2&boundary<=1":
                hits = touch(x)
                y = max(hits, key=hits.get)
                side = set(occ[x]) | slots[y]
                bd = [v for v, ids in slots.items() if ids & side and ids - side]
                ok = hits[y] == 2 and len(bd) <= 1
            elif test == "four-singleton&three":
                contacts = ((n, v, t) for v in fours if single(v) for t, n in touch(v).items())
                count, x, y = min(contacts, key=lambda a: (self.contact_order.index(a[0]), *a[1:]))
                ok = count in (1, 2)
            else:
                raise ValueError("unknown dispatch predicate")
            if observation is not None:
                observation["path"].append(node if ok else "!" + node)
            node = yes if ok else no

        if observation is not None:
            observation["action"] = node
        if node in ("tiny", "binary", "cover"):
            return node, []
        if node == "split":
            return node, [(0, g) for g in groups]
        if node == "pair-reduce":
            x, y = pair
            name, rows = pair_reduce(f, x, y, slots[abs(x)] | slots[abs(y)])
            return name, [self.clean(rows)]
        if node == "large":
            if len(occ[-x]) == 1 and not single(x):
                return branch("big-rare", x, extra=(-rare(x),))
            return branch("big", x)
        if node == "guard-delete":
            g = tuple((tuple(z for z in c if z != x) if i == guard else c, w) for i, (c, w) in enumerate(f))
            return "guard", [self.clean(g)]
        if node in ("five-rare", "four-rare"):
            y = rare(x)
            return branch(node, x, (y,) if node == "four-rare" else (), extra=(-y,))
        if node == "cubic-branch":
            return branch("cubic", x, tuple(z for i in occ[x] if (z := other(i, x))), (rare(x),))
        if node == "one-port":
            common, rows = port_reduce(f, side, bd)
            paid, child = self.clean(rows)
            return node, [(common + paid, child)]
        if node in ("singleton-branch", "mixed-balanced"):
            return branch("mixed-22" if node == "mixed-balanced" else f"mixed-singleton-{count}", x, (y,), (y,))
        if node in ("five-singleton", "five-32", "regular-contact", "regular-22", "balanced-contact"):
            return branch("mixed-contact" if node == "balanced-contact" else node, x)
        raise ValueError("uncovered component")

    def best_branch(self, f, name, children):
        """Keep the certified split unless both assignments strictly improve its sum."""
        best=sum(mass(g, self.bases) for _,g in children)
        for v in fields(f)[1]:
            trial=[self.clean(restrict(f,[x])) for x in (v,-v)]
            if any(len(g)>=len(f) for _,g in trial):
                continue
            cost=sum(mass(g, self.bases) for _,g in trial)
            if cost<best:
                best,name,children=cost,f"probe/{v}",trial
        return name,children

    def visit(self, f):
        name, children = self.step(f)
        if self.probe and name != "split" and len(children)==2:
            name, children = self.best_branch(f,name,children)
        if self.trace:
            print(json.dumps(dict(rule=name, features=measure_features(f, self.bases),
                                  children=[measure_features(g, self.bases) for _, g in children])),
                  file=self.trace)
        if name == "tiny":
            return tiny(f)
        if name == "binary":
            return binary(f, self.bases)
        if name == "cover":
            occ, vs = fields(f)
            units = {occ[-x][0] for x in vs}
            return cover({i:w for i, (_, w) in enumerate(f) if i not in units},
                         [(frozenset(occ[x]), f[occ[-x][0]][1]) for x in vs])
        if name == "split":
            if (sum(len(g) for _, g in children) != len(f) or
                    max(mass(g, self.bases) for _, g in children) > mass(f, self.bases)):
                raise ValueError("invalid split")
            return sum(self.visit(g) for _, g in children)
        if sum(mass(g, self.bases) for _, g in children) > mass(f, self.bases):
            raise ValueError(f"potential increased at {name}")
        for _, g in children:
            if not (len(g) < len(f) or name == "guard" and len(g) == len(f)
                    and sum(len(c) for c, w in g) < sum(len(c) for c, w in f)):
                raise ValueError("nondecreasing rank")
        return min(p + self.visit(g) for p, g in children)

    def optimum(self, rows):
        pay, f = self.clean(rows)
        return pay + self.visit(f)

    def assignment(self, rows):
        # Polynomial-space self-reduction, including autarkies and private selectors.
        paid, current = self.clean(rows)
        initial = self.last
        optimum = self.visit(current)
        answer = []
        for v in sorted({abs(z) for c, w in rows for z in c}):
            attempt = restrict(current, [v])
            if self.optimum(attempt) == optimum:
                current = attempt
                answer.append(v)
            else:
                current = restrict(current, [-v])
        if sum(w for _, w in current) != optimum:
            raise ValueError("witness recovery failed")
        answer = restore(initial, answer)
        if sum(w for row, w in rows if not any((abs(v) in answer) == (v > 0) for v in row)) != paid+optimum:
            raise ValueError("invalid inverse cleanup")
        return paid+optimum, sorted(answer)


def read_wcnf(path):
    return parse_wcnf(Path(path).read_text())


def parse_wcnf(text):
    rows = []
    for line in text.splitlines():
        if not line.strip() or line.lstrip()[0] in "cp":
            continue
        weight, *clause, zero = map(int, line.split())
        if zero:
            raise ValueError("missing WCNF terminator")
        rows.append((tuple(clause), weight))
    return tuple(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input")
    parser.add_argument("--probe", action="store_true")
    parser.add_argument("--witness", action="store_true")
    parser.add_argument("--trace", type=Path)
    args = parser.parse_args()
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    rows = read_wcnf(args.input)
    sys.setrecursionlimit(max(1000, 32*len(rows)+300))
    with Solver(args.trace.open("w") if args.trace else None, probe=args.probe) as solver:
        if args.witness:
            penalty, true = solver.assignment(rows)
            print(json.dumps(dict(penalty=penalty, true=true)))
        else:
            print(solver.optimum(rows))
