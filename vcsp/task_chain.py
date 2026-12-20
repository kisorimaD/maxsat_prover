"""Build a fixed-instance chain, retaining a minimizing preimage at each step."""

from .core import INF, assignments, encoded, require
from .tasks import instance

FORMAT = "vcsp-task-chain-1"


def minima(side, ports):
    from .core import integer

    data = side["instance"]
    n = integer(data["n"], 0, 18)
    require(len(set(ports)) == len(ports), "duplicate port")
    for x in ports:
        integer(x, 1, n)
    f = instance(side["task"], data, explicit=True)
    table = {}
    for ones in assignments(range(1, n + 1)):
        key = ones.intersection(ports)
        value = f.value(ones)
        if key not in table or value < table[key][0]:
            table[key] = value, ones
    return table


def chain(states, boundaries):
    require(len(states) == len(boundaries) + 1 and boundaries, "expected a nonempty chain")
    steps, preimages = [], []
    shift, work = 0, 0
    for a, b, ports in zip(states, states[1:], boundaries):
        left, right = minima(a, ports), minima(b, ports)
        delta = None
        for key, (x, _) in left.items():
            y = right[key][0]
            require((x == INF) == (y == INF), f"changed feasibility at ports {sorted(key)}")
            if x != INF:
                if delta is None:
                    delta = x - y
                require(delta == x - y, f"nonconstant shift at ports {sorted(key)}")
        delta = delta or 0
        count = 2 ** a["instance"]["n"] + 2 ** b["instance"]["n"]
        steps.append({"ports": ports, "shift": encoded(delta), "evaluations": count})
        preimages.append(left)
        shift += delta
        work += count
    cost, ones = minima(states[-1], [])[frozenset()]
    work += 2 ** states[-1]["instance"]["n"]
    path = []
    if cost != INF:
        path.append(sorted(ones))
        for table, ports in reversed(list(zip(preimages, boundaries))):
            _, ones = table[ones.intersection(ports)]
            path.append(sorted(ones))
        path.reverse()
    return {
        "format": FORMAT,
        "states": states,
        "steps": steps,
        "path": path,
        "shift": encoded(shift),
        "cost": encoded(INF if cost == INF else cost + shift),
        "evaluations": work,
    }


def projection(side, ports):
    """Compile the boundary into a normalized dense factor in a new language.

    Keep original port numbers. Holes below the largest port are free and have
    zero charge. The omitted additive minimum is recovered by the chain.
    """
    table = minima(side, ports)
    floor = min(v for v, _ in table.values())
    if ports:
        dense = {}
        for ones, (value, _) in table.items():
            key = "".join("1" if x in ones else "0" for x in ports)
            dense[key] = None if value == INF else encoded(value - floor)
        spec = {"table": dense, "negated": False}
        rows = [["boundary", ports]]
    else:
        spec = {"op": "or", "arity": [0, 0], "cost": None, "negated": False}
        rows = [["boundary", []]] if floor == INF else []
    task = {
        "format": "boolean-task-1",
        "name": "Projected boundary",
        "variable_cost": [0, 0],
        "functions": {"boundary": spec},
    }
    return {"task": task, "instance": {"n": max(ports, default=0), "rows": rows}}
