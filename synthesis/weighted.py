"""Interpreter of checked v3 trees. It never enumerates unknown neighbourhoods."""
from collections import defaultdict, OrderedDict
from fractions import Fraction
from itertools import product
from operator import eq, ge, gt, le, lt

from . import triples
from .language import TINY, TRIPLES, require


def read_wcnf(text):
    """Parse all-soft WCNF, preserving arbitrary-size weights and multiplicity."""
    rows, header, current = [], None, []
    for line in text.splitlines():
        bits = line.split()
        if not bits or bits[0] == "c":
            continue
        if bits[0] == "p":
            require(header is None and not rows and not current and len(bits) == 4 and bits[1] == "wcnf",
                    "expected one all-soft WCNF header")
            header = tuple(map(int, bits[2:]))
            require(min(header) >= 0, "negative WCNF dimensions")
            continue
        for number in map(int, bits):
            if number:
                current.append(number)
            else:
                require(current and current[0] > 0, "expected a positive clause weight")
                rows.append((tuple(current[1:]), current[0]))
                current = []
    require(not current, "missing final clause terminator")
    if header:
        require(len(rows) == header[1] and all(abs(x) <= header[0] for c, _ in rows for x in c),
                "WCNF header disagrees with input")
    return tuple(rows)


def positions(rows):
    occ = defaultdict(list)
    for i, (row, _) in enumerate(rows):
        for v in row:
            occ[v].append(i)
    return occ


def components(rows):
    """Partition normalized instances by unsigned incidence in input order."""
    occ = positions(rows)
    seen = set()
    for i in range(len(rows)):
        if i in seen:
            continue
        todo, indices, names = [i], [], set()
        seen.add(i)
        while todo:
            j = todo.pop()
            indices.append(j)
            for literal in rows[j][0]:
                x = abs(literal)
                if x in names:
                    continue
                names.add(x)
                for k in occ[x]+occ[-x]:
                    if k not in seen:
                        todo.append(k)
                        seen.add(k)
        yield names, tuple(rows[j] for j in sorted(indices))


def holds(lit, values):
    return values.get(abs(lit), False) == (lit > 0)


def score(rows, values):
    return sum(w for row, w in rows if any(holds(v, values) for v in row))


def lift(rows, unknown, values):
    """Choose values of at most two eliminated variables on the original block."""
    return max((values | dict(zip(unknown, bits))
                for bits in product((False, True), repeat=len(unknown))),
               key=lambda a: score(rows, a))


def restrict(rows, truths):
    truths = set(truths)
    require(not any(-x in truths for x in truths), "contradictory branch")
    offset = sum(w for c, w in rows if not truths.isdisjoint(c))
    return offset, tuple((tuple(v for v in c if -v not in truths), w)
                         for c, w in rows if truths.isdisjoint(c))


def clean(rows, *, degree_three=False, log=None):
    """Reward normalization keeps clause multiplicity, including equal weights."""
    undo, offset = [], 0
    while True:
        kept = []
        for c, w in rows:
            literals = set(c)
            if any(-v in literals for v in literals):
                offset += w
            elif literals:
                kept.append((tuple(sorted(literals)), w))
        rows = tuple(kept)
        occ = positions(rows)
        variables = sorted(set(map(abs, occ)))
        pure = next((v if occ[v] else -v for v in variables if not occ[v] or not occ[-v]), None)
        if pure:
            undo.append((pure, None))
            delta, rows = restrict(rows, [pure])
            offset += delta
            continue
        x = next((v for v in variables if len(occ[v]) == len(occ[-v]) == 1), None)
        if x is None:
            if degree_three:
                step = triples.reduce(rows, occ, variables, undo, log)
                if step:
                    delta, rows = step
                    offset += delta
                    continue
            return offset, rows, undo
        a, b = occ[x][0], occ[-x][0]
        block = rows[a], rows[b]
        undo.append((x, block))
        offset += max(w for _, w in block)
        joined = tuple(l for c, _ in block for l in c if abs(l) != x)
        rows = tuple(pair for i, pair in enumerate(rows) if i not in (a, b)) + (
            (joined, min(w for _, w in block)),)


def oriented(x, occ):
    x = abs(x)
    return x if len(occ[x]) >= len(occ[-x]) else -x


def feature(rows, occ, x, name):
    p, n = len(occ[abs(x)]), len(occ[-abs(x)])
    if name == "degree":
        return p+n
    if name == "majority":
        return max(p, n)
    if name == "rare-length":
        return len(rows[occ[-oriented(x, occ)][0]][0]) if min(p, n) == 1 else 0
    if name == "binary-contacts":
        return sum(len(rows[i][0]) == 2 for i in occ[x]+occ[-x])
    return dict(positive=p, negative=n, minority=min(p, n))[name]


COMPARISONS = {"<": lt, "<=": le, "=": eq, ">=": ge, ">": gt}


def test(a, op, b):
    return COMPARISONS[op](a, b)


def dispatch(tree, rows, log, occ=None):
    if occ is None:
        occ = positions(rows)
    sources = {"all": sorted(set(map(abs, occ)))}
    selected = None
    node = tree
    while node["kind"] in ("select", "test"):
        if node["kind"] == "select":
            domain = sources[node["source"]]
            selected = domain[0] if node["by"] == "first" else max(domain, key=lambda x: len(occ[x])+len(occ[-x]))
            log("select", variable=selected, source=node["source"], method=node["by"])
            node = node["next"]
        else:
            scope, name, op, threshold = node["test"]
            if scope == "formula":
                yes = test(len(rows), op, threshold)
            elif scope == "selected":
                yes = test(feature(rows, occ, selected, name), op, threshold)
            else:
                eligible = [v for v in sources["all"] if test(feature(rows, occ, v, name), op, threshold)]
                yes = bool(eligible)
                if yes:
                    sources[node["witness"]] = eligible
            log("test", test=node["test"], result=yes)
            node = node["yes" if yes else "no"]
    return node, selected


def tiny(rows):
    require(len(rows) <= TINY, "tiny terminal outside the proved bound")
    occ = positions(rows)
    values = {0: {}}
    for v in sorted(set(map(abs, occ))):
        values = {mask | sum(1 << i for i in occ[lit]): assignment | {v: lit > 0}
                  for mask, assignment in values.items() for lit in (-v, v)}
    return max(((score(rows, a), a) for a in values.values()), key=lambda pair: pair[0])


def matching(rows):
    import networkx as nx

    occ = positions(rows)
    oriented_vars = [oriented(v, occ) for v in sorted(set(map(abs, occ)))]
    units = {occ[-x][0] for x in oriented_vars}
    singles = {i: (w, None) for i, (_, w) in enumerate(rows) if i not in units}
    graph = nx.Graph()
    for x in oriented_vars:
        w = rows[occ[-x][0]][1]
        for i in occ[x]:
            if w < singles[i][0]:
                singles[i] = w, x
    for x in oriented_vars:
        i, j = occ[x]
        gain = singles[i][0]+singles[j][0]-rows[occ[-x][0]][1]
        if gain > graph.get_edge_data(i, j, {}).get("weight", 0):
            graph.add_edge(i, j, weight=gain, variable=x)
    taken, covered = set(), set()
    for i, j in nx.max_weight_matching(graph):
        taken.add(graph[i][j]["variable"])
        covered.update((i, j))
    taken.update(x for i, (_, x) in singles.items() if i not in covered and x is not None)
    answer = {abs(x): (x in taken) == (x > 0) for x in oriented_vars}
    return score(rows, answer), answer


def weight(expr, values):
    op, args = next(iter(expr.items()))
    if op == "integer":
        return int(args)
    if op == "input":
        return values[args]
    return {"sum": sum, "min": min, "max": max}[op](weight(x, values) for x in args)


def observed(node, choice, index=None):
    """Look up one recorded edge without re-enumerating any possible inputs."""
    def key(c):
        if isinstance(c, str):
            return c
        if isinstance(c, dict):
            return tuple(c["degrees"]), tuple(c["placements"])
        return tuple(map(tuple, c))

    if index is None:
        child = next((e["child"] for e in node["children"] if e["choice"] == choice), None)
    else:
        # A finite experiment can have thousands of different layouts at
        # the same position. The index lives exactly as long as this tree.
        if id(node) not in index:
            index[id(node)] = {key(e["choice"]): e["child"] for e in node["children"]}
        child = index[id(node)].get(key(choice))
    require(child is not None, "input outside the certified neighbour domain")
    return child


class Neighbourhood:
    """Map proof clause IDs and signed variable names to the observed input."""
    def __init__(self, rows, x, order, log, occ=None):
        self.rows, self.log = rows, log
        self.occ = positions(rows) if occ is None else occ
        self.names = {1: x}
        sides = {s: iter(self.occ[s*x]) for s in (-1, 1)}
        self.slots = [next(sides[s]) for s in order]
        self.fresh = max(map(abs, self.occ))

    def tail(self, slot):
        exposed = set(map(abs, self.names.values()))
        return tuple(v for v in self.rows[slot][0] if abs(v) not in exposed)

    def inspect(self, node, index=None):
        while node["kind"] == "inspect":
            i = self.slots[node["clause"]-1]
            tail = self.tail(i)
            choice = "nonempty" if tail else "empty"
            y = None
            if node["op"] == "expose-neighbour" and tail:
                y = tail[0]
                self.names[node["fresh"]] = y
                pos, neg = self.occ[y], self.occ[-y]
                choice = dict(degrees=[len(pos), len(neg)],
                              placements=[int(j in pos)-int(j in neg) for j in self.slots])
                known = set(self.slots)
                self.slots.extend(j for j in pos+neg if j not in known)
            self.log("inspect", clause=i, site=node["clause"], op=node["op"], choice=choice, literal=y)
            node = observed(node, choice, index)
        self.inputs = {j: self.rows[i][1] for j, i in enumerate(self.slots, 1)}
        self.tails = {j: self.tail(i) for j, i in enumerate(self.slots, 1)}
        used = set(self.slots)
        self.outside = tuple(row for i, row in enumerate(self.rows) if i not in used)
        return node["proof"]

    def name(self, literal):
        x = self.names[abs(literal)]
        return x if literal > 0 else -x

    def realize(self, snapshot):
        return tuple((tuple(self.name(v) for v in c["literals"])+
                      tuple(v for t in c["tails"] for v in self.tails[t["id"]]),
                      weight(c["weight"], self.inputs)) for c in snapshot["clauses"])

    def execute(self, node, recurse):
        kind = node["kind"]
        block = self.realize(node["formula"])
        if kind == "call":
            child = block+self.outside
            require(len(child) < len(self.rows), "recursive call without clause progress")
            return recurse(child)
        if kind == "fold":
            for group in node["groups"]:
                for s in map(abs, group["head"]):
                    if s not in self.names:
                        self.fresh += 1
                        self.names[s] = self.fresh
        self.log("action", rule=kind, pivot=self.name(node["pivot"]) if "pivot" in node else None)
        best = None
        for j, edge in enumerate(node["alternatives"]):
            gain, a = self.execute(edge["proof"], recurse)
            gain += weight(edge["offset"], self.inputs)
            if kind in ("fold", "resolve11"):
                unknown = node["internal"] if kind == "fold" else [node["pivot"]]
                a = lift(block, [abs(self.name(v)) for v in unknown], a)
            elif kind == "cover":
                images = [v if type(v) is bool else holds(self.name(v), a) for v in edge["images"]]
                a = a | {abs(self.name(v)): val == (self.name(v) > 0)
                         for v, val in zip(node["variables"], images)}
            else:
                pivot = node["pivot"]
                truths = [self.name(-pivot if j else pivot)]
                if kind == "minority" and j:
                    rare = next(c["literals"] for c in node["formula"]["clauses"] if -pivot in c["literals"])
                    truths += [self.name(-v) for v in rare if v != -pivot]
                a = a | {abs(v): v > 0 for v in truths}
            if best is None or gain > best[0]:
                best = gain, a
        return best


class Solver:
    def __init__(self, config, tree, trace=None):
        self.config, self.tree, self.trace = config, tree, trace
        self.outcomes = {}
        self.calls = 0
        self.memo = OrderedDict() if tree["kind"] == "components" else None
        self.hits = 0
        self.triples = config.get("measure") == TRIPLES
        if self.triples:
            self.q = Fraction(config["target"])
            self.discount = Fraction(config["domain"]["discount"])
            self.frontiers = []
            self.ratios = {}

    def log(self, event, **fields):
        if self.trace is not None:
            self.trace.append(dict(event=event, **fields))

    def branch(self, rows, choices):
        best = None
        for truths in choices:
            gain, child = restrict(rows, truths)
            value, a = self.visit(child)
            if best is None or value+gain > best[0]:
                best = value+gain, a | {abs(v): v > 0 for v in truths}
        return best

    def visit(self, rows):
        self.calls += 1
        offset, current, undo = clean(rows, degree_three=self.triples, log=self.log if self.trace is not None else None)
        self.log("normalize", m=len(rows), residual=len(current), offset=offset)
        if self.triples:
            m, n = len(current), triples.count(current)
            require(n <= m, "missing degree-three injection")
            if self.frontiers:
                self.frontiers[-1].append((m, n))
            self.frontiers.append([])
        if not current:
            reward, a = 0, {}
        elif self.memo is None:
            reward, a = self.step(current)
        else:
            reward, a = self.partition(current)
        if self.triples:
            # Collect all normalized calls of the local program, including
            # repeated residuals and empty children, at their common parent.
            children = self.frontiers.pop()
            delta = tuple((size-m, number-n) for size, number in children)
            price = self.ratios.get(delta)
            if price is None:
                require(all(d < 0 for d, _ in delta), "recursive call without progress")
                price = sum(self.q**d * self.discount**h for d, h in delta)
                require(price <= 1, "joint degree-three mass exceeded")
                if len(self.ratios) < 4096:
                    self.ratios[delta] = price
            if self.trace is not None:
                self.log("mass", parent=(m, n), children=children, price=str(price))
        for pivot, block in reversed(undo):
            if block is None:
                a[abs(pivot)] = pivot > 0
            else:
                a = lift(block, [pivot], a)
        return reward+offset, a

    def partition(self, rows):
        # Reuse only identical normalized inputs, including weights, IDs
        # and multiplicities. Store a copy before normalization is undone.
        if rows in self.memo:
            self.hits += 1
            self.log("cache-hit", m=len(rows))
            self.memo.move_to_end(rows)
            value, a = self.memo[rows]
            return value, a.copy()
        parts = list(components(rows))
        if len(parts) == 1:
            value, a = self.step(rows)
        else:
            sizes = [len(g) for _, g in parts]
            require(min(sizes) >= 3 and sum(sizes) == len(rows), "component rank")
            self.log("components", sizes=sizes)
            value, a = 0, {}
            for names, child in parts:
                gain, b = self.visit(child)
                value += gain
                # Private fold selectors of a child may share their
                # numeric IDs with original variables of a sibling.
                a.update({x: b.get(x, False) for x in names})
        if len(self.memo) >= 4096:
            self.memo.popitem(last=False)
        self.memo[rows] = value, a.copy()
        return value, a

    def step(self, rows):
        domain = self.config["domain"]
        if domain["kind"] == "finite":
            from .finite import applicable, execute
            if applicable(rows, domain):
                return execute(self, rows)
        # All decisions up to the first rewrite see the same clause IDs.
        # Rebuild the incidence index only on entry to a new residual.
        occ = positions(rows)
        if domain["kind"] == "template":
            if self.calls == 1:
                for x in sorted(occ, key=lambda v: (abs(v), v < 0)):
                    if (len(occ[x]), len(occ[-x])) != (domain["positive"], domain["negative"]):
                        continue
                    if domain["rare"] != "any" and (len(rows[occ[-x][0]][0]) == 1) != (domain["rare"] == "unit"):
                        continue
                    self.log("centre", variable=x)
                    local = Neighbourhood(rows, x, domain["order"], self.log, occ)
                    return local.execute(local.inspect(self.tree, self.outcomes), self.visit)
                raise ValueError("no matching centre for local certificate")
        elif domain["kind"] == "symbolic":
            policy = self.tree if self.memo is None else self.tree["next"]
            node, v = dispatch(policy, rows, self.log, occ)
            kind = node["kind"]
            if kind == "terminal":
                self.log("terminal", name=node["name"])
                return (tiny if node["name"] == "tiny" else matching)(rows)
            x = oriented(v, occ)
            if kind == "assign-both":
                self.log("action", rule=kind, pivot=x, guaranteed_drops=node["drops"])
                return self.branch(rows, [[x], [-x]])
            p, n = node["degree"]
            local = Neighbourhood(rows, x, [1]*p+[-1]*n, self.log, occ)
            return local.execute(local.inspect(node["proof"], self.outcomes), self.visit)
        # One-step family and bench certificates do not assert induction on
        # arbitrary residuals. Use an explicit exact split outside their scope.
        x = min(map(abs, occ))
        self.log("outside-domain", pivot=x)
        return self.branch(rows, [[x], [-x]])

    def solve(self, rows):
        self.calls = 0
        if self.triples:
            self.frontiers.clear()
        if self.memo is not None:
            self.memo.clear()
            self.hits = 0
        rows = tuple(rows)
        require(all(type(w) is int and w > 0 and all(type(x) is int and x for x in c)
                    for c, w in rows), "invalid soft input")
        reward, values = self.visit(rows)
        require(score(rows, values) == reward, "failed to restore the optimal assignment")
        variables = {abs(v) for row, _ in rows for v in row}
        result = dict(reward=reward, penalty=sum(w for _, w in rows)-reward,
                      true=sorted(v for v in variables if values.get(v)), calls=self.calls)
        if self.memo is not None:
            result.update(cache_hits=self.hits)
            self.memo.clear()
        return result
