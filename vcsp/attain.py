"""Match concrete inputs to the inequalities supporting a fitted policy.

These samples are strictly post-search. A proposed execution must realize
both effect vectors on the same input, at the same first matching test.
"""

from .core import Formula, convert, require
from .facts import injection
from .measure import delta
from .weighted import classify, clean, incidence, select

AXES = ("m", "degree3", "low_units", "degree4")


def positions(f):
    occ = incidence(f)
    return injection({v: set(occ[v] + occ[-v]) for v in f.variables})


def run(policy, sample):
    root, actions = clean(sample)
    if actions or not root.factors:
        return None
    kind, calls, record = select(root, policy["tree"], policy["pairs"], policy["projection"])
    if kind != "split" or "focus" in record or record["pins"] != [[1], [-1]]:
        return None
    pivot = classify(root, incidence(root), 8)[tuple(record["star"])]
    arms = []
    effects = []
    for side, _ in calls:
        child, frames = clean(side)
        steps = [move for _, move in frames]
        changes = delta(root, child, AXES)
        effects.append([changes[axis] for axis in AXES])
        arms.append(dict(steps=steps, injection=positions(child)))
    if effects != record["worst"]:
        return None
    return dict(
        input=sample.data(),
        pivot=pivot,
        injection=positions(root),
        arms=arms,
        star=record["star"],
        result=record.get("result"),
        effects=effects,
    )


def smaller(f):
    """Neighbours for minimization, in decreasing order of simplification."""
    data = [(c.args, int(c.cost)) for c in f.factors]
    for i in range(len(data)):
        yield convert("weighted", data[:i] + data[i + 1 :])
    for i, (args, weight) in enumerate(data):
        for j in range(len(args)):
            yield convert("weighted", data[:i] + [(args[:j] + args[j + 1 :], weight)] + data[i + 1 :])
        if weight > 1:
            yield convert("weighted", data[:i] + [(args, 1)] + data[i + 1 :])


def shrink(sample, policy, cut):
    """Greedily minimize, requiring the same checked root experiment.

    The final pass is exhaustive only in the single-edit neighbourhood.
    No minimality statement is trusted by the attainment checker.
    """
    from verifier.vcsp.attain import check_sample

    check_sample(sample, policy, cut)
    stats = dict(tested=0, accepted=0)
    while True:
        parent = Formula.parse(sample["input"])
        stats["last_pass"] = 0
        for candidate in smaller(parent):
            stats["tested"] += 1
            stats["last_pass"] += 1
            alternate = run(policy, candidate)
            if alternate is None or alternate["star"] != sample["star"]:
                continue
            try:
                check_sample(alternate, policy, cut)
            except ValueError:
                continue
            sample = alternate
            stats["accepted"] += 1
            break
        else:
            return sample, dict(
                stats, slots=len(parent.factors), literals=sum(len(c.args) for c in parent.factors)
            )


def certificate(proof, inputs, *, minimize=False, report=None):
    """Require evidence for every cut. Never infer a missing case from a price."""
    policy = proof["policy"]
    require("pairs" in policy["tree"], "attainment needs the extended Weighted strategy")
    samples = [s for f in inputs if (s := run(policy, f)) is not None]
    selected = []
    for cut in proof["cuts"]:
        i, j, *tail = cut["address"]
        test = policy["tree"]["phases"][i]["tests"][j]
        leaf = test["alternatives"][tail[0]] if tail else test
        matches = [
            s
            for s in samples
            if s["star"] == test["star"]
            and s["effects"] == leaf["worst"]
            and s["result"] == leaf.get("result")
        ]
        require(matches, f"no matching root execution for {test['star']} at {cut['address']}")
        best = min(matches, key=lambda x: len(x["input"]["factors"]))
        if minimize:
            best, stats = shrink(best, policy, cut)
            if report is not None:
                report.setdefault("minimization", []).append(dict(address=cut["address"], **stats))
        selected.append(best)
    return dict(format="vcsp-attainment-1", proof=proof, samples=selected)
