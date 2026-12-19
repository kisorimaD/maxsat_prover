"""Turn an unequal boundary row into an actual formula with a wrong optimum."""

from verifier.vcsp.counts import left, validate_left
from verifier.vcsp.local import analyze
from verifier.vcsp.predicates import applicable, validate_query

from .core import INF, Factor, Formula, fields, require
from .embedding import instantiate
from .library import bundle
from .pattern import LIMIT, RULE, names, new_names


def proposal(doc, key=None):
    """Select a bare conjecture or a saved interactive draft."""
    if doc["format"] == RULE:
        require(key is None, "a bare rule has no ID")
        return doc, [], []
    require(doc["format"] == "vcsp-library-1", "expected a transition or open library")
    choices = [item for item in doc["open"] if key is None or item.get("id") == key]
    require(len(choices) == 1, "select one saved draft with --id")
    item = choices[0]
    require(not item.get("assumptions"), "unresolved manual assumptions")
    rule = item.get("rule")
    require(rule and rule["pattern"] == item["config"]["pattern"], "missing or stale proposal")
    return rule, item["config"]["grammar"]["outside"], item["tests"]


def refute(rule, outside=(), tests=()):
    fields(rule, "format", "pattern", "actions")
    require(rule["format"] == RULE, "expected a local rule")
    p, actions = rule["pattern"], rule["actions"]
    doc = dict(format="vcsp-refutation-1", rule=rule, outside=list(outside), tests=list(tests))
    validate_left(left(doc))
    for test in tests:
        validate_query(test, p)
    analysis = analyze(p, actions)
    require(analysis["admissible"], "output outside the profile, not a cost comparison")
    require(not analysis["equivalent"], "proposal preserves the boundary optimum")
    row = analysis["witness"]
    report = dict(boundary=row, removed_units=0)

    def pending(reason):
        report["open"] = reason
        return bundle([], [dict(reason=reason, conjecture=doc, boundary=row)]), report

    roles = sorted(names(p))
    positions = list(range(len(p["rows"])))
    match = dict(roles=roles, positions=positions)
    ports = set(roles) - set(p["private"])
    # Make every tail nonempty where permitted. Prefer separate exterior
    # names, sharing them only if needed to fit the truth table. Signs
    # realize the desired bits when all the new names are false.
    lengths = {t: max(lo, int(hi != 0)) for t, (lo, hi) in p["tails"].items()}
    width = max(lengths.values(), default=0)
    extra = max(len(new_names(p, a)) for a in actions)
    if len(roles) + width + extra > LIMIT:
        return pending("too many names for concrete exhaustive replay")
    start = max(roles, default=0) + 1
    separate = len(roles) + sum(lengths.values()) + extra <= LIMIT
    fresh = list(range(start, start + (sum(lengths.values()) if separate else width)))
    slot = 0
    spans = {}
    for tag in dict.fromkeys(t for _, _, t in p["rows"] if t):
        spans[tag] = fresh[slot : slot + lengths[tag]]
        if separate:
            slot += lengths[tag]
    weights = p["weights"]
    if weights in ("*", "layer"):
        weights = row.get("weights", [1] * len(positions))
    hard = weights == "hard"
    factors = []
    for i, (op, head, t) in enumerate(p["rows"]):
        sign = -1 if t and row["tails"][t] else 1
        tail = [sign * x for x in spans.get(t, [])]
        factors.append(Factor(op, head + tail, INF if hard else weights[i]))

    # The worst finite soft cost on either side is strictly smaller
    # than one violated fixing unit. Hard units enforce the same bits
    # without any finite substitute for infinity.
    strong = INF
    if not hard:
        added = max(len(a["emit"]) for a in actions)
        strong = 1 + sum(weights) + added * max(weights) + len(outside)
    pins = [x if x in row["ports"] else -x for x in sorted(ports)] + [-x for x in fresh]

    def attempt(fixed, equal=False):
        other = [Factor("or", [lit], 1) for lit in dict.fromkeys(outside) if lit not in fixed]
        terms = factors + other + [Factor("or", [lit], strong) for lit in fixed]
        if equal:
            terms = [Factor(c.op, c.args, 1) for c in terms]
        f = Formula(p["profile"], tuple(terms), ceiling=0 if hard else sum(c.cost for c in terms))
        if not applicable(doc, f, match):
            return None
        before = f.optimum()[0]
        after = min(instantiate(f, p, a, match, outside).optimum()[0] for a in actions)
        return f if before != after else None

    example = attempt(pins)
    if example is None:
        return pending("boundary row did not yield an example satisfying all conditions")
    # Keep the actual matched slots, all outside literals and every test.
    # A smaller set of artificial units often already exposes the mistake.
    if len(example.variables) + extra <= 10:
        for i in reversed(range(len(pins))):
            candidate = attempt(pins[:i] + pins[i + 1 :])
            if candidate is not None:
                example = candidate
                pins.pop(i)
                report["removed_units"] += 1
        if p["weights"] in ("*", "layer"):
            example = attempt(pins, equal=True) or example
    return dict(doc, input=example.data(), match=match), report
