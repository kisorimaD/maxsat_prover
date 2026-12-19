"""Check simultaneous concrete attainment of both arms of each tangent.

The supported root fragment has simple binary splits, optionally after
a cubic binary-group observation. The children may need arbitrarily
many ordinary two-occurrence projections before the next clean node.
Unsupported trace shapes cannot be used to claim attainment.
"""

from itertools import combinations

from vcsp.core import Formula, fields, require
from vcsp.measure import delta
from verifier.v2.fold import minimal, minimum_size, supports

from .steps import canonical, check_patch
from .tangents import replay as tangents
from .windows import occurrence
from .witness import reduced, simple

AXES = ("m", "degree3", "low_units", "degree4")


def prove_refusals(f, policy):
    """The verifier does not call the solver, matcher or pair synthesizer."""
    bodies = {frozenset(row.args) for row in f.factors}
    for x, y in combinations(f.variables, 2):
        touched = [row for row in bodies if x in row or -x in row or y in row or -y in row]
        heads = {i: row & {x, -x, y, -y} for i, row in enumerate(touched)}
        if not any(len(head) == 2 for head in heads.values()):
            continue
        if max(sum(v in row or -v in row for row in touched) for v in (x, y)) > 5:
            continue
        # The number of distinct nonempty cofactors is a lower bound
        # on any catalog grouping. Require it to equal the original size.
        require(
            minimum_size(minimal(set(supports(heads, (x, y))))) == len(heads),
            "an earlier pair projection is possible",
        )
    for row in bodies:
        require(all(row - {x} | {-x} not in bodies for x in row), "an earlier common layer applies")
    if policy["projection"] is not None:
        for x in f.variables:
            slots = [row for row in bodies if x in row or -x in row]
            if len(slots) <= 4:
                require(not frozenset.intersection(*slots), "an earlier shared literal applies")
    for test in policy["tree"]["interfaces"]["tests"]:
        require(occurrence(f, test["window"]) is None, "an earlier neighbourhood matches")


def first_test(f, tree):
    """Compute each star from its two multisets of widths, including ties."""
    widths = {x: [len(c.args) for c in f.factors if x in c.args] for v in f.variables for x in (v, -v)}
    stars = {}
    for v in sorted(f.variables):
        x = v if len(widths[v]) >= len(widths[-v]) else -v
        a, b = widths[x], widths[-x]
        if len(a) + len(b) >= 8:
            count = min(4, len(b))
            key = (8 - count, count, 0, 0, 0)
        else:
            key = (len(a), len(b), a.count(1) - b.count(1), a.count(2), b.count(2))
        stars.setdefault(key, x)
    for i, phase in enumerate(tree["phases"]):
        for j, node in enumerate(phase["tests"]):
            key = tuple(node["star"])
            if key not in stars:
                continue
            x = stars[key]
            require("inspect" not in node, "contact recentering not supported in this trace")
            loc = [i, j]
            leaf = node
            if "probe" in node:
                require(phase["cap"] == 3 and node["probe"] in (-1, 1), "unsupported observation")
                literal = x * node["probe"]
                neighbours = {
                    abs(y)
                    for c in f.factors
                    if literal in c.args and len(c.args) == 2
                    for y in c.args
                    if y != literal
                }
                require(neighbours, "binary group absent")
                paid = {abs(c.args[0]) for c in f.factors if len(c.args) == 1}
                result = "unit" if neighbours & paid else "free"
                (k,) = [a for a, record in enumerate(node["alternatives"]) if record["result"] == result]
                loc.append(k)
                leaf = node["alternatives"][k]
            require(leaf["pins"] == [[1], [-1]], "unsupported additional pin")
            return loc, node, leaf, x
    raise ValueError("the sample is terminal")


def contract(f, step):
    """Check the very next simplification, including the fixed tie order."""
    simple(f)
    for v in sorted(f.variables):
        ids = [i for i, c in enumerate(f.factors) if v in c.args or -v in c.args]
        signs = {x for i in ids for x in f.factors[i].args if abs(x) == v}
        require(len(signs) == 2, "a pure literal precedes this projection")
        if len(ids) > 2:
            continue
        tail = sorted({x for i in ids for x in f.factors[i].args if abs(x) != v}, key=abs)
        require(tail and len(set(map(abs, tail))) == len(tail), "expected a surviving OR")
        weight = min(f.factors[i].cost for i in ids)
        expect = dict(take=ids, private=[v], constant=0, put=[["or", tail, int(weight)]], witness=None)
        require(canonical(step) == canonical(expect), "different cleanup or order")
        return check_patch(f, step)
    raise ValueError("no further ordinary projection")


def check_sample(sample, policy, cut):
    fields(sample, "input", "injection", "pivot", "arms", "star", "result", "effects")
    f = Formula.parse(sample["input"])
    require(f.profile == "weighted" and f.offset == 0 and f.variables, "expected a native parent")
    reduced(f, sample["injection"])
    require(f.ceiling == sum(c.cost for c in f.factors), "wrong WCNF reward ceiling")
    prove_refusals(f, policy)
    loc, root, leaf, x = first_test(f, policy["tree"])
    require(
        loc == cut["address"] and canonical(root["star"]) == canonical(sample["star"]),
        "different first matching test",
    )
    require(
        type(sample["pivot"]) is int and sample["pivot"] == x and sample["result"] == leaf.get("result"),
        "wrong root observation",
    )
    require(type(sample["arms"]) is list and len(sample["arms"]) == 2, "need both arms")
    effects = []
    for pin, arm in zip((x, -x), sample["arms"], strict=True):
        fields(arm, "steps", "injection")
        g = f.restrict([pin])
        require(type(arm["steps"]) is list, "expected cleanup steps")
        for step in arm["steps"]:
            g = contract(g, step)
        reduced(g, arm["injection"])
        changes = delta(f, g, AXES)
        effects.append([changes[k] for k in AXES])
    require(
        canonical(effects) == canonical(sample["effects"]) == canonical(leaf["worst"]),
        "concrete pair of effects does not attain the cut",
    )
    return dict(
        address=loc,
        star=root["star"],
        pivot=x,
        variables=len(f.variables),
        slots=len(f.factors),
        effects=effects,
        projections=[len(a["steps"]) for a in sample["arms"]],
    )


def replay(doc):
    fields(doc, "format", "proof", "samples")
    require(doc["format"] == "vcsp-attainment-1", "unknown attainment format")
    proof = doc["proof"]
    result = tangents(proof)
    policy = proof["policy"]
    require(set(policy["point"]) == set(AXES) and "pairs" in policy["tree"], "expected extended policy")
    require(type(doc["samples"]) is list and len(doc["samples"]) == len(proof["cuts"]), "missing example")
    claims = [check_sample(s, policy, c) for s, c in zip(doc["samples"], proof["cuts"], strict=True)]
    return dict(result, scope="realized-root-effects", samples=claims)
