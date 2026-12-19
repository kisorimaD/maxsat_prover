"""Replay equality of two finite Boolean cost tables at a shared interface."""

from vcsp.core import INF, assignments, encoded, fields, integer, require
from vcsp.tasks import instance

FORMAT = "vcsp-comparison-1"


def projected(side, ports):
    fields(side, "task", "instance")
    data = side["instance"]
    n = integer(data["n"], 0, 18)
    require(all(v <= n for v in ports), "port outside instance")
    f = instance(side["task"], data, explicit=True)
    result = {}
    for ones in assignments(range(1, n + 1)):
        key = ports.intersection(ones)
        result[key] = min(result.get(key, INF), f.value(ones))
    return result


def compare(left, right, ports):
    require(type(ports) is list, "expected list of ports")
    public = frozenset(integer(x, 1) for x in ports)
    require(len(public) == len(ports), "duplicate port")
    a, b = projected(left, public), projected(right, public)
    for row in assignments(sorted(public)):
        if a[row] != b[row]:
            return {
                "equivalent": False,
                "true": sorted(row),
                "before": encoded(a[row]),
                "after": encoded(b[row]),
            }
    return {"equivalent": True, "rows": len(a)}


def replay(doc):
    fields(doc, "format", "left", "right", "ports", "result")
    require(doc["format"] == FORMAT, "wrong comparison format")
    result = compare(doc["left"], doc["right"], doc["ports"])
    claim = doc["result"]
    fields(claim, *result)
    require(type(claim["equivalent"]) is bool, "expected Boolean comparison")
    if result["equivalent"]:
        integer(claim["rows"], 1)
    else:
        require(type(claim["true"]) is list, "expected assignment")
        for x in claim["true"]:
            integer(x, 1)
        for key in ("before", "after"):
            require(type(claim[key]) is not bool, "invalid cost")
    require(result == claim, "incorrect comparison result")
    return dict(status="verified", scope="fixed-tables", **result)
