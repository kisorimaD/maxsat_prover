"""One attainable obstruction for a specified ordered policy and feature set."""

from vcsp.core import INF, Formula, fields, integer, rational, require
from vcsp.measure import delta

from .bounds import replay_weighted
from .steps import canonical


def simple(f):
    """No elementary clause or unit simplification is available."""
    bodies = {frozenset(c.args) for c in f.factors}
    require(len(bodies) == len(f.factors), "duplicate clause")
    for c in f.factors:
        require(
            c.op == "or"
            and c.cost != INF
            and c.cost.denominator == 1
            and c.args
            and len(set(map(abs, c.args))) == len(c.args),
            "invalid or unclean clause",
        )
        if len(c.args) == 1:
            require(frozenset([-c.args[0]]) not in bodies, "opposite units")


def reduced(f, injection):
    """Check that the preliminary clean-up has no action on this state."""
    simple(f)
    require(
        type(injection) is list and len(set(injection)) == len(injection) == len(f.variables),
        "missing distinct positions",
    )
    for x, i in zip(sorted(f.variables), injection):
        pos = [j for j, c in enumerate(f.factors) if x in c.args]
        neg = [j for j, c in enumerate(f.factors) if -x in c.args]
        require(pos and neg and len(pos) + len(neg) >= 3, "pure or contractible")
        require(integer(i) in pos + neg, "wrong assignment of slot")


def replay(doc):
    fields(doc, "format", "input", "policy", "states", "price_at", "effects")
    require(doc["format"] == "vcsp-obstruction-1", "unknown obstruction")
    policy = doc["policy"]
    info = replay_weighted(policy)
    f = Formula.parse(doc["input"])
    require(f.profile == "weighted" and f.variables and f.offset == 0, "missing weighted parent")
    require(all(len(c.args) == 2 for c in f.factors), "expected a binary instance")
    require(len(doc["states"]) == 3, "missing arm")
    reduced(f, doc["states"][0])
    pivots = []
    for x in sorted(f.variables):
        a, b = [sum(v in c.args for c in f.factors) for v in (x, -x)]
        require(sorted((a, b)) == [2, 3], "not a uniform star")
        pivots.append(x if a > b else -x)
    # No union of <=4 or private triple before this test is possible.
    (test,) = [
        c for phase in policy["tree"]["phases"] for c in phase["tests"] if c["star"] == [3, 2, 0, 3, 2]
    ]
    require(test["pins"] == [[1], [-1]], "different pivot action")
    effects = []
    for sign, alloc in zip((1, -1), doc["states"][1:]):
        child = f.restrict([sign * pivots[0]])
        reduced(child, alloc)
        change = delta(f, child, policy["point"])
        require(
            all(v == 0 for key, v in change.items() if key != "m"),
            "other coordinates can affect this inequality",
        )
        effects.append(change)
    require(canonical(effects) == canonical(doc["effects"]), "reported effect differs from input")
    q = rational(doc["price_at"])
    price = sum(q ** v["m"] for v in effects)
    require(1 < q < rational(info["q"]) and price > 1, "the cheaper base is not excluded")
    return dict(
        status="verified",
        scope="one-instance-fixed-policy",
        effects=effects,
        excluded_through=str(q),
        price=str(price),
        accepted=info["q"],
    )
