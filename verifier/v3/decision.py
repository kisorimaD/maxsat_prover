"""Structural checks common to finite and unbounded decisions."""
from synthesis.language import encode, fields, require, tests


def compare(value, op, threshold):
    return {"<": value < threshold, "<=": value <= threshold,
            "=": value == threshold, ">=": value >= threshold, ">": value > threshold}[op]


def frozen(node, fixed, path, report):
    if fixed is None or fixed == {"kind": "hole"}:
        return {}
    if fixed == {"kind": "local-hole"}:
        require(node["kind"] not in ("select", "test"), "changed a frozen classifier")
        return {}
    children = {"select": ("next",), "test": ("yes", "no")}.get(node["kind"], ())
    require(node.keys() == fixed.keys() and all(encode(node[k]) == encode(fixed[k])
            for k in node if k not in children), "manual fragment mismatch")
    report.manual.append(path)
    if not children:
        report.fixed_subtrees.append(path)
    return fixed


def validate_test(node, binding, index, config):
    require(index < config["limits"]["tests"], "test depth exceeded")
    atom = node["test"]
    require(type(atom) is list and len(atom) == 4 and type(atom[3]) is int and
            tuple(atom) in tests(config), "unavailable predicate")
    extra = []
    if atom[0] == "exists-variable":
        extra.append("witness")
        require(node["witness"] == f"w{index}", "wrong existential witness")
    if atom[0] == "selected":
        extra.append("binding")
        require(binding and node["binding"] == binding, "unbound or substituted selected variable")
    fields(node, ["kind", "test", "yes", "no"]+extra)
    return atom


def validate_selection(node, witnesses, config):
    fields(node, ["kind", "source", "by", "next"])
    require(node["source"] == "all" or node["source"] in witnesses, "unproved witness")
    require(node["by"] in config["select"], "unavailable selection")
