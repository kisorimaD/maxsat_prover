"""Check adjacent boundaries, additive accounting and the whole lifted path."""

from vcsp.core import INF, encoded, fields, integer, rational, require
from vcsp.tasks import instance

from .comparison import projected
from .task_rules import same


def replay(doc, expected=None):
    fields(doc, "format", "states", "steps", "path", "shift", "cost", "evaluations")
    require(doc["format"] == "vcsp-task-chain-1", "expected task chain")
    states, steps, path = doc["states"], doc["steps"], doc["path"]
    require(
        type(states) is list and type(steps) is list and steps and len(states) == len(steps) + 1,
        "chain length mismatch",
    )
    if expected is not None:
        same(states[0]["task"], expected, "different initial task")
    total_shift, work = 0, 0
    for a, b, step in zip(states, states[1:], steps):
        fields(step, "ports", "shift", "evaluations")
        require(type(step["ports"]) is list, "expected ports")
        ports = frozenset(integer(x, 1) for x in step["ports"])
        require(len(ports) == len(step["ports"]), "duplicate port")
        delta = rational(step["shift"])
        left, right = projected(a, ports), projected(b, ports)
        for key, v in right.items():
            require(left[key] == (INF if v == INF else v + delta), "changed boundary cost")
        if all(v == INF for v in right.values()):
            require(delta == 0, "indeterminate shift must be zero")
        total_shift += delta
        count = 2 ** a["instance"]["n"] + 2 ** b["instance"]["n"]
        require(integer(step["evaluations"]) == count, "step work mismatch")
        work += count
    optimum = projected(states[-1], frozenset())[frozenset()]
    work += 2 ** states[-1]["instance"]["n"]
    require(integer(doc["evaluations"]) == work, "incorrect chain work")
    require(rational(doc["shift"]) == total_shift, "incorrect total shift")
    require(type(path) is list, "expected lifted assignments")
    answer = None
    if optimum == INF:
        require(not path, "infeasible chain has a witness")
    else:
        require(len(path) == len(states), "missing reconstruction")
        for i in reversed(range(len(states))):
            s, chosen = states[i], path[i]
            require(type(chosen) is list, "expected assignment")
            ones = {integer(x, 1, s["instance"]["n"]) for x in chosen}
            require(chosen == sorted(ones), "noncanonical assignment")
            if i < len(steps):
                ports = set(steps[i]["ports"])
                require(ones & ports == ports.intersection(path[i + 1]), "changed reconstructed port")
                optimum += rational(steps[i]["shift"])
            f = instance(s["task"], s["instance"], explicit=True)
            require(f.value(ones) == optimum, "incorrect lifted cost")
        answer = {"true": path[0], "cost": encoded(optimum)}
    same(doc["cost"], encoded(optimum), "wrong initial objective")
    return {
        "status": "verified",
        "scope": "fixed-tables",
        "task": states[0]["task"]["name"],
        "steps": len(steps),
        "shift": encoded(total_shift),
        "evaluations": work,
        "answer": answer,
    }
