"""Interpreter for checked table strategies. Work on literal-indexed factors
and explicit unary costs throughout, including after leaving the input language.
"""

from collections import Counter, defaultdict

from .core import (
    INF,
    CostSum,
    Factor,
    assignments,
    encoded,
    integer,
    read,
    require,
    total,
)
from .table_cut import cut
from .tasks import instance, load


def normalize(factors):
    """Remove aliases in gates before counting neighbours or branching."""
    offset, rows = [], []
    for row in factors:
        if not row.args:
            offset.append(row.at(set()))
        elif row.op == "table":
            rows.append(row)
        else:
            args = dict.fromkeys(row.args)
            if any(-x in args for x in args):
                offset.append(0 if row.op == "or" else row.cost)
            else:
                rows.append(Factor(row.op, tuple(args), row.cost))
    return total(offset), tuple(rows)


def components(rows):
    """Split once at the root. Unary charges stay with their variable."""
    occurrences = defaultdict(list)
    for i, row in enumerate(rows):
        for v in row.args:
            occurrences[abs(v)].append(i)
    seen = set()
    for i in range(len(rows)):
        if i in seen:
            continue
        block, stack = [], [i]
        while stack:
            j = stack.pop()
            if j in seen:
                continue
            seen.add(j)
            block.append(rows[j])
            for v in rows[j].args:
                stack.extend(occurrences.pop(abs(v), ()))
        yield tuple(block)


def measure(rows):
    return sum(len(r.args) - 1 for r in rows)


def restrict(rows, pins):
    fixed = frozenset(pins)
    costs, result = [], []
    for row in rows:
        value, residual = row.restrict(fixed)
        costs.append(value)
        if residual is not None:
            result.append(residual)
    return total(costs), tuple(result)


def project(rows, x, ports):
    """Eliminate x and retain an argmin for every assignment on its boundary."""
    incident, rest = [], []
    for r in rows:
        (incident if x in r.args or -x in r.args else rest).append(r)
    local = CostSum(tuple(incident))
    costs, choices = [], set()
    for mask in range(1 << len(ports)):
        ones = frozenset(v for i, v in enumerate(ports) if (mask >> i) & 1)
        a, b = local.value(ones), local.value(ones | {x})
        if b < a:
            choices.add(ones)
        costs.append(min(a, b))
    if ports:
        rest.append(Factor("table", ports, costs))
    return (0 if ports else costs[0]), tuple(rest), (x, frozenset(ports), choices)


def unary_choices(rows):
    values = defaultdict(lambda: [[], []])
    for r in rows:
        if len(r.args) == 1:
            x = abs(r.args[0])
            values[x][0].append(r.at(set()))
            values[x][1].append(r.at({x}))
    return {x: (total(a), total(b)) for x, (a, b) in values.items()}


def block_minimum(row, names, baseline, unary):
    def cost(s):
        return total([row.at(s)] + [unary[v][v in s] for v in names])

    if row.op == "table":
        return min(assignments(sorted(names)), key=cost)
    if not row.at(baseline) or any(min(unary[x]) == INF for x in names):
        return baseline
    # AND fixes every literal. For OR, flip a single literal with
    # minimum extra charge. Baseline charges are finite here.
    if row.op == "and":
        satisfied = {v for v in row.args if v > 0}
    else:

        def extra(x):
            other = unary[x][x not in baseline]
            return INF if other == INF else other - unary[x][x in baseline]

        pivot = min(names, key=extra)
        satisfied = baseline ^ {pivot}
    return min((baseline, satisfied), key=cost)


def disjoint(rows):
    """Independent unary choices plus one optimization per disjoint block."""
    unary = unary_choices(rows)
    ones = {x for x, (a, b) in unary.items() if b < a}
    for r in rows:
        if len(r.args) == 1:
            continue
        names = set(map(abs, r.args))
        baseline = ones & names

        choice = block_minimum(r, names, baseline, unary)
        ones.difference_update(names)
        ones.update(choice)
    return CostSum(rows).value(ones), ones


def forbidden(rows):
    """Return one infeasible tuple in actual variable coordinates."""
    for r in rows:
        if len(r.args) == 1:
            continue
        if r.op == "table":
            if INF not in r.cost:
                continue
            mask = r.cost.index(INF)
            return tuple(x if (mask >> i) & 1 else -x for i, x in enumerate(r.args))
        require(r.cost == INF, "soft gate in support terminal")
        # All literals false violates both OR and AND.
        return tuple(-x for x in r.args)
    return ()


def neighbourhood(rows):
    degree, neighbours = Counter(), defaultdict(set)
    for r in rows:
        names = set(map(abs, r.args))
        for x in names:
            degree[x] += int(len(names) > 1)
            # Only sets with at most two ports are used for projection.
            if len(neighbours[x]) <= 2:
                if len(names) > 3:
                    neighbours[x].update(abs(v) for v in r.args[:4] if abs(v) != x)
                else:
                    neighbours[x].update(names - {x})
    return degree, neighbours


def lift(ones, frames):
    result = set(ones)
    for frame in reversed(frames):
        if type(frame) is list:
            result.update(x for x in frame if x > 0)
        else:
            x, ports, choices = frame
            if result.intersection(ports) in choices:
                result.add(x)
    return result


def preferences(libraries, task):
    from verifier.vcsp.task_rules import replay

    accepted = defaultdict(set)
    for doc in libraries:
        replay(doc, task)
        if "entries" in doc:
            items = ((e, e["action"]) for e in doc["entries"])
        else:
            source = doc["source"]["entries"]
            items = ((r, source[r["entry"]]["action"]) for r in doc["results"])
        for entry, action in items:
            if action[0] == "prefer" and entry["guard"]["scope"] not in ("impossible", "incompatible"):
                accepted[entry["function"]].add(tuple(action[1:]))
    return accepted


def preferred_pins(rules, data, objective):
    """Intersect all contributions in variable coordinates, including charges."""
    allowed = defaultdict(lambda: {0, 1})
    for item, row in zip(data["rows"], objective.factors):
        for i, lit in enumerate(row.args):
            options = set()
            for bit in (0, 1):
                if (i, bit) not in rules.get(item[0], ()):
                    continue
                # Check even proven inequalities against actual parameters.
                stride = 1 << i
                if all(c <= row.cost[j ^ stride] for j, c in enumerate(row.cost) if (j >> i) & 1 == bit):
                    options.add(bit ^ int(lit < 0))
            allowed[abs(lit)] &= options
    pins = []
    for row in objective.factors[len(data["rows"]) :]:
        x = row.args[0]
        if x in allowed:
            for bit in sorted(allowed[x]):
                if row.cost[bit] <= row.cost[1 - bit]:
                    pins.append(x if bit else -x)
                    break
    return pins


class TableSolver:
    def __init__(self, doc, *, libraries=(), audit=False, trace=None):
        from verifier.vcsp.task import replay

        self.report = replay(doc)
        require(self.report["status"] == "verified", "incomplete table coverage")
        require(
            isinstance(doc["policy"], dict) and doc["policy"]["format"] == "vcsp-table-policy-1",
            "expected a table strategy",
        )
        self.task = doc["task"]
        self.rules = preferences(libraries, self.task)
        self.method = self.report["backend"]
        self.proof = doc["policy"]["coverage"]
        self.audit, self.trace = audit, trace
        self.stats = Counter()

    def event(self, action, **data):
        self.stats[action] += 1
        if self.trace is not None:
            self.trace.append(dict(action=action, **data))

    def solve(self, data, k=None):
        if self.rules and not isinstance(data, dict):
            data = read(data)
        if isinstance(data, dict):
            objective = instance(self.task, data, explicit=True)
        else:
            objective = load(self.task, data, explicit=True)
        if k is not None:
            integer(k)
        shift, rows = normalize(objective.factors)
        self.stats.clear()
        self.stats.update(n=len(objective.variables), measure=measure(rows))
        pins = preferred_pins(self.rules, data, objective) if self.rules else []
        if pins:
            delta, rows = restrict(rows, pins)
            shift = total((shift, delta))
            self.event("prefer", pins=pins)
        witness = {x for x in pins if x > 0}
        best = shift
        for block in components(rows):
            if best == INF:
                break
            self.stats["components"] += 1
            cost, chosen = self.component(block)
            best = total((best, cost))
            if chosen is not None:
                witness.update(chosen)
        if self.audit and len(objective.variables) <= 18:
            require(objective.optimum()[0] == best, "table audit failed")
        if best == INF or (k is not None and best > k):
            return None
        require(objective.value(witness) == best, "incorrect reconstruction")
        return {"true": sorted(witness), "cost": encoded(best)}

    def component(self, block):
        stack = [(0, block, [])]
        best, witness = INF, None
        while stack:
            offset, rows, frames = stack.pop()
            self.stats["calls"] += 1
            if offset >= best:
                self.event("prune")
                continue
            if self.method == "dominance":
                bit = self.proof["cases"][1]
                self.event("pin-all", bit=bit)
                ones = CostSum(rows).variables if bit else set()
                value = CostSum(rows).value(ones)
            elif self.method == "cut":
                self.event("cut")
                value, ones = cut(rows, CostSum(rows).variables)
            elif self.method == "support":
                bad = forbidden(rows)
                if bad:
                    arms = [list(bad[:i]) + [-x] for i, x in enumerate(bad)]
                    self.branch(stack, offset, rows, frames, arms)
                    continue
                self.event("unary-minimum")
                ones = {x for x, (a, b) in unary_choices(rows).items() if b < a}
                value = CostSum(rows).value(ones)
            else:
                branched = False
                while True:
                    degree, neighbours = neighbourhood(rows)
                    if max(degree.values(), default=0) <= 1:
                        self.event("disjoint")
                        value, ones = disjoint(rows)
                        break
                    x = next((x for x, ports in neighbours.items() if len(ports) <= 2), None)
                    if x is None:
                        pivot = max(degree, key=degree.get)
                        self.branch(stack, offset, rows, frames, [[-pivot], [pivot]])
                        branched = True
                        break
                    ports = tuple(sorted(neighbours[x]))
                    shift, residual, frame = project(rows, x, ports)
                    require(measure(residual) <= measure(rows), "projection increased measure")
                    self.event("project", variable=x, ports=list(ports), shift=encoded(shift))
                    frames.append(frame)
                    offset, rows = total((offset, shift)), residual
                if branched:
                    continue
            cost = total((offset, value))
            if cost < best:
                best, witness = cost, lift(ones, frames)
                require(CostSum(block).value(witness) == best, "incorrect component reconstruction")
        return best, witness

    def branch(self, stack, offset, rows, frames, arms):
        drops = self.proof["cases"][-1]["drops"]
        require(len(arms) <= len(drops), "uncovered branch")
        self.event("branch", arms=arms, measure=measure(rows))
        for pins, minimum in reversed(list(zip(arms, drops))):
            shift, child = restrict(rows, pins)
            drop = measure(rows) - measure(child) if self.method == "eliminate" else len(set(map(abs, pins)))
            require(drop >= minimum, "insufficient progress")
            stack.append((total((offset, shift)), child, frames + [pins]))
