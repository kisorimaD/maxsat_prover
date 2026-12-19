"""Join independently replayed obligations to the local proof on each v3 path."""
from decimal import Decimal, localcontext
from fractions import Fraction

from synthesis.language import encode, read_json, require
from verifier.v3 import verify
from .priority import table


def decimal(value, digits=12):
    with localcontext() as ctx:
        ctx.prec = digits
        x = Fraction(value)
        return str((Decimal(x.numerator)/Decimal(x.denominator)).normalize())


def price(value):
    if value is None:
        return "—"
    x = Fraction(value)
    if 0 < abs(x-1) < Fraction(1, 10**10):
        return ("1 − " if x < 1 else "1 + ") + decimal(abs(x-1), 4)
    return decimal(x)


def actions(root, domain):
    """The verifier may enumerate outcomes in a different order than the file."""
    located = {}

    def visit(node, path):
        kind = node["kind"]
        if kind == "bench":
            visit(node["tree"], path)
        elif kind == "components":
            visit(node["next"], path+["connected"])
        elif kind == "test":
            for side in ("yes", "no"):
                visit(node[side], path+[[node["test"], side]])
        elif kind == "select":
            visit(node["next"], path+[["select", node["source"], node["by"]]])
        elif kind == "local":
            visit(node["proof"], path)
        elif kind in ("inspect", "observe"):
            for edge in node["children"]:
                branch = ([node["test"]] if domain == "coupled" else
                          [node["op"], node.get("clause", node.get("site"))])
                visit(edge["child"], path+[[*branch, edge["choice"]]])
        elif kind in ("strategy", "products", "pair-fold", "coupled"):
            located[encode(path)] = node.get("proof", node)

    if domain != "priority":
        visit(root, [domain] if domain in ("template", "coupled") else [])
    return located


def explore(lines):
    header = read_json(lines[0])
    report = verify(lines, header["profile"])
    cfg = header["config"]
    target = report.get("fitted", report["q"])
    tree = read_json(lines[1])["tree"]
    local = actions(tree, cfg["domain"]["kind"])
    fallback = {}
    if tree["kind"] == "priority":
        fallback = table(tree["control"], tree.get("short"))
        branches = fallback["branches"]
        require(len(branches) == report.get("short_scenarios", sum(report["families"].values())) and
                branches[0]["id"] in report["active"], "incorrect Priority display")
        if "attainment" in report:
            witnessed = report["attainment"]["instances"]
            require(witnessed.keys() <= {r["id"] for r in branches}, "unknown supporting branch")
            for branch in branches:
                key = branch["id"]
                if key in witnessed:
                    source = tree["attainment"][key]["source"]
                    largest = max(abs(v) for c, _ in source for v in c)
                    rows = [" ".join(map(str, (w, *c, 0))) for c, w in source]
                    branch["wcnf"] = "\n".join([f"p wcnf {largest} {len(source)}", *rows, ""])
                    branch["witness"] = witnessed[key]
        for check in fallback["checks"]:
            if check["kind"] == "induction":
                check["prices"] = [price(Fraction(*pair)) for pair in check["checks"]]
    dispatch = {}
    for i, branch in enumerate(report.get("dispatch", [])):
        for j in range(*branch["leaves"]):
            dispatch[j] = i
    issues = {encode(o["path"]): i for i, o in enumerate(report["obligations"])}
    rows = []
    for index, leaf in enumerate(report["leaves"]):
        path = encode(leaf["path"])
        rows.append(dict(leaf=index, issue=issues.pop(path, None), group=dispatch.get(index),
                         proof=local.get(path), price=price(leaf["cost"])))
    # A missing action has no price. Keep it visible ahead of the most
    # expensive measured paths. Preserve the original IDs in the report.
    rows.sort(key=lambda r: Fraction(report["leaves"][r["leaf"]]["cost"]), reverse=True)
    open_rows = [dict(leaf=None, issue=i, price="—", group=None) for i in issues.values()]
    comparisons = [dict(name=name, before=price(info["baseline"]), after=price(info["chosen"]))
                   for name, info in report.get("comparison", {}).items()]
    q = decimal(target, 17)
    return dict(view="synthesis", report=report, rows=open_rows+rows, q=q, q_exact=Fraction(q) == Fraction(target),
                target=target, maximum=price(report["maximum"]), comparisons=comparisons,
                config={k: v for k, v in cfg.items() if k != "fixed"}, **fallback)
