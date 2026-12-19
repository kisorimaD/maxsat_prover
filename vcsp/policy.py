"""Learn an ordering of tests, actions and rational feature prices.

Remove the cheapest eligible classes first. The remaining set is a
negative observation. Its largest possible degree or the presence of
units can change all subsequent prices. No Priority selector is used.
"""

from copy import deepcopy
from fractions import Fraction
from functools import lru_cache
from time import monotonic

from .core import integer, rational, require
from .edge import schedule
from .envelope import actions, neighbours, probes, scenarios
from .packing import WINDOWS
from .stars import RAY, alphabet, context, neighbours_bounded, two_positions, uncredited
from .windows import parse_constraints, tests_for

FORMAT = "vcsp-policy-1"


def mass(point, effect):
    value = point[0] ** effect[0] * point[1] ** effect[1] * point[2] ** effect[2]
    return value if len(point) == 3 else value * point[3] ** effect[3]


def auxiliary(point, pairs=None):
    q, a, u = point[:3]
    # Explicit routing charges two private names and at most d more
    # losses for d>=2. At d=1 no external support fits in one slot.
    upper = max(1 / (q * a * u), 1 / (q * a**2 * u**2))
    if len(point) == 4:
        b = point[3]
        if pairs is None:
            edge, prices = schedule(q * a * u)
            limit = prices[-1]
        else:
            edge, limit = rational(pairs["edge"]), rational(pairs["vertices"][-1])
        upper = max(upper, a / b**2, limit / q, edge / (q * a * u))
    return upper if len(point) == 4 else max(upper, 1 / (q * a**3 * u**2))


@lru_cache(None)
def options(key, ctx, pins_allowed, feature, project, extended):
    return tuple(
        (pins, scenarios(key, ctx, pins, feature, project, extended))
        for pins in actions(key, extended)
        if pins_allowed or max(map(len, pins)) == 1
    )


def sweep(
    point,
    *,
    pins_allowed=True,
    build=False,
    feature="low_units",
    project=True,
    windows=WINDOWS,
    horizon=9,
    minority_only=False,
):
    """Minimax elimination over observable classes, without a prescribed order."""
    extended = len(point) == 4
    integer(horizon, 8, 10)

    @lru_cache(None)
    def worst(branch):
        return max((mass(point, row), row) for row in branch)

    @lru_cache(None)
    def cost(terms):
        return sum(worst(side)[0] for side in terms)

    @lru_cache(None)
    def score(choices):
        return min((cost(terms), pins, terms) for pins, terms in choices)

    def witness(terms):
        return [list(worst(opts)[1]) for opts in terms]

    def inspect(key, ctx):
        price, pins, terms = score(options(key, ctx, pins_allowed, feature, project, extended))
        record = None
        if extended and pins_allowed and ctx[0] == 3:
            for direction, count in zip((1, -1), key[3:], strict=True):
                if not count:
                    continue
                alternatives = []
                bound = 0
                for other, side, flags, ends in neighbours(key, ctx, direction, feature, project):
                    value, focus = min((cost(t), i) for i, t in enumerate(ends))
                    bound = max(bound, value)
                    if build:
                        alternatives.append(
                            dict(
                                other=list(other),
                                side=side,
                                marked=list(flags),
                                focus=focus,
                                worst=witness(ends[focus]),
                            )
                        )
                if bound < price:
                    price = bound
                    if build:
                        record = dict(star=list(key), inspect=direction, alternatives=alternatives)
        if extended and pins_allowed and ctx[0] == key[0] + key[1] and ctx[0] in (3, 4, 5):
            directions = [d for d, n in zip((1, -1), key[3:], strict=True) if n]
            if len(directions) == 2 and ctx[0] < 5:
                directions.append(0)
            if ctx[0] == 4 and key[1] == 1 and key[2] != -1 and not key[4]:
                directions.append("port")
            for direction in directions:
                variants = [
                    (label, score(choices))
                    for label, choices in probes(key, ctx, direction, feature, project)
                ]
                value = max(result[0] for _, result in variants)
                if value < price:
                    price = value
                    if build:
                        choices = [
                            dict(result=label, pins=[list(v) for v in rows], worst=witness(sides))
                            for label, (_, rows, sides) in variants
                        ]
                        record = dict(star=list(key), probe=direction, alternatives=choices)
        if build and not record:
            record = dict(star=list(key), pins=[list(a) for a in pins], worst=witness(terms))
        return price, record

    def terminal(key):
        if not extended:
            return neighbours_bounded(key)
        return two_positions(key) and (not minority_only or key[2] == -1)

    left = set(alphabet(RAY + extended))
    bottleneck = auxiliary(point)
    steps = []
    while left and not all(map(terminal, left)):
        ctx = context(left, extended)
        if extended:
            ctx += (windows, horizon)
        # A two-position terminal star has degree three and a unit.
        # Removing it cannot strengthen any phase predicate. Keeping
        # it for the terminal avoids unnecessary constraints at refit.
        live = {k for k in left if not extended or not terminal(k)}
        prices = {k: inspect(k, ctx) for k in live}
        # Only a complete refusal can strengthen the next context.
        predicates = [
            [k for k in live if k[0] + k[1] == ctx[0]],
            [k for k in live if not k[2]],
            [k for k in live if uncredited(k, extended)],
            [k for k in live if not terminal(k)],
        ]
        if extended and ctx[0] in (4, 5):
            predicates.append([k for k in live if not k[2] and k[0] + k[1] == ctx[0]])
        if extended and ctx[0] == 4:
            predicates.append([k for k in live if k[:3] != (3, 1, -1) and sum(k[:2]) == 4])
        cutoff = min(max(prices[k][0] for k in group) for group in predicates if group)
        removed = {k for k in live if prices[k][0] <= cutoff}
        if build:
            cases = [prices[k][1] for k in sorted(removed)]
            entry = dict(cap=ctx[0], units=ctx[1], covered=ctx[2], tests=cases)
            if extended:
                entry["marked"] = ctx[3]
                entry["unpriced"] = ctx[4]
            steps.append(entry)
        bottleneck = max(bottleneck, cutoff)
        left -= removed
    if build:
        tree = dict(phases=steps, terminal=[list(k) for k in sorted(left)])
        if extended:
            from .edge import terminal as edge_terminal
            from .interfaces import synthesize

            tree["pairs"] = edge_terminal(point[0] * point[1] * point[2])
            tree["horizon"] = horizon
            tree["interfaces"] = dict(tests=tests_for(windows), table=synthesize())
        return bottleneck, tree
    return bottleneck


def fixed_rows(tree, feature, project):
    extended = "pairs" in tree
    for node in tree["phases"]:
        ctx = (node["cap"], node["units"], node["covered"])
        if extended:
            ctx += (
                node["marked"],
                node["unpriced"],
                parse_constraints(tree["interfaces"]["tests"]),
                tree["horizon"],
            )
        for case in node["tests"]:
            key = tuple(case["star"])
            if "probe" in case:
                for choice in case["alternatives"]:
                    pins = tuple(map(tuple, choice["pins"]))
                    obs = case["probe"], choice["result"]
                    yield choice, scenarios(key, ctx, pins, feature, project, extended, obs)
            elif "inspect" in case:
                choices = neighbours(key, ctx, case["inspect"], feature, project)
                for choice, (_, _, _, pair) in zip(case["alternatives"], choices, strict=True):
                    yield choice, pair[choice["focus"]]
            else:
                pins = tuple(map(tuple, case["pins"]))
                yield case, scenarios(key, ctx, pins, feature, project, extended)


def fixed_cost(tree, feature, project):
    """Compile the set of scenarios, keeping all formerly nonmaximal ones."""
    rows = {terms for _, terms in fixed_rows(tree, feature, project)}
    sides = {side for terms in rows for side in terms}

    def value(point):
        costs = {side: max(mass(point, row) for row in side) for side in sides}
        return max(
            [auxiliary(point, tree.get("pairs"))] + [sum(costs[side] for side in terms) for terms in rows]
        )

    return value


def reprice_tree(tree, point, feature="low_units", project=True):
    """Change only the evidence for the maximum, never test order or actions."""
    result = deepcopy(tree)
    for case, terms in fixed_rows(result, feature, project):
        case["worst"] = [list(max((mass(point, row), row) for row in side)[1]) for side in terms]
    return result


def fit(
    *,
    feature="low_units",
    project=True,
    features=2,
    pins_allowed=True,
    tree=None,
    history=None,
    grid=10**12,
    windows=WINDOWS,
    horizon=9,
    minority_only=False,
):
    """Numerical proposals only. The final sweep, including pricing,
    is redone from scratch with exact arithmetic, as is proof replay.
    """
    require(features in (1, 2, 3, 4), "expected one to four features")
    extended = "pairs" in tree if tree is not None else features == 4
    dimension = 4 if extended else 3
    require(features <= dimension and (not extended or feature == "low_units"), "incompatible features")
    objective = (
        (
            lambda point: sweep(
                point,
                pins_allowed=pins_allowed,
                feature=feature,
                project=project,
                windows=windows,
                horizon=horizon,
                minority_only=minority_only,
            )
        )
        if tree is None
        else fixed_cost(tree, feature, project)
    )

    def loss(x):
        point = tuple(map(float, x)) + (1.0,) * (dimension - features)
        return point[0] + 2 * max(0.0, objective(point) - 1)

    start = monotonic()
    if features == 1:
        proposal = [1.5]
    elif extended:
        from .optimize import polish

        # A geometric sequence of initial discounts. Alternate the
        # observable decision tree with a convex refit on that tree.
        # Different initial prices can break a tie in test order.
        # The chosen order influences the next fit even when both
        # programs have the same maximum before fitting.
        proposals = []
        for origin in (1.32, 1.35, 1.40) if tree is None else (2.0,):
            trial = [origin] + [origin ** (-1 / (2**j)) if j <= features else 1.0 for j in (2, 3, 4)]
            for _ in range(10):
                current = (
                    tree
                    or sweep(
                        trial,
                        pins_allowed=pins_allowed,
                        build=True,
                        feature=feature,
                        project=project,
                        windows=windows,
                        horizon=horizon,
                        minority_only=minority_only,
                    )[1]
                )
                result = polish(current, trial, feature, project, features, history, adapt=tree is None)
                done = abs(result[0] - trial[0]) < 1e-11
                trial = result
                if tree is not None or done:
                    break
            proposals.append(trial)
        proposal = min(proposals, key=lambda p: p[0] + 2 * max(0, objective(p) - 1))
    else:
        from scipy.optimize import minimize

        result = minimize(
            loss,
            [1.37, 0.95, 0.99][:features],
            method="Nelder-Mead",
            bounds=[(1.2, 2)] + [(0.8, 1)] * (features - 1),
            options={"maxiter": 500, "xatol": 1e-12, "fatol": 1e-13},
        )
        proposal = list(map(float, result.x))

    def on_grid(proposal):
        bases = [Fraction(round(float(v) * grid), grid) for v in proposal[1:features]]
        bases.extend([Fraction(1)] * (dimension - features))
        if extended:
            bases[0] = min(bases[0], bases[2] ** 2)
        lo, hi = grid, 2 * grid
        # Locate the point cheaply, then move up on the rational grid as needed.
        while hi - lo > 1:
            middle = (lo + hi) // 2
            if objective((middle / grid, *map(float, bases))) <= 1:
                hi = middle
            else:
                lo = middle
        point = Fraction(hi, grid), *bases
        check = objective(point)
        while check > 1:
            hi += 1
            require(hi <= 2 * grid, "no feasible point on grid")
            point = Fraction(hi, grid), *bases
            check = objective(point)
        return point, check

    point, check = on_grid(proposal)
    if extended and tree is None:
        # Start a final refit at a feasible point, holding the generated
        # terminal schedule fixed. A tiny slack in one price can otherwise
        # affect the rounded q by hundreds of grid cells.
        chosen = sweep(
            point,
            pins_allowed=pins_allowed,
            build=True,
            feature=feature,
            project=project,
            windows=windows,
            horizon=horizon,
            minority_only=minority_only,
        )[1]
        final = polish(chosen, list(map(float, point)), feature, project, features, history)
        if abs(final[0] - float(point[0])) > 1.0 / grid:
            point, check = min((point, check), on_grid(final))
    if history is not None:
        history.append(
            dict(
                feature=feature,
                projection=project,
                features=features,
                pins=pins_allowed,
                fixed=tree is not None,
                grid=grid,
                point=list(map(str, point)),
                maximum=str(check),
                seconds=round(monotonic() - start, 4),
            )
        )
    return point


def weighted(
    features=None,
    *,
    feature="low_units",
    project=True,
    pins_allowed=True,
    point=None,
    history=None,
    pairs=None,
    tree=None,
    windows=WINDOWS,
    horizon=9,
    minority_only=False,
):
    from .guards import learn
    from .pairs import catalog
    from .transport import routes
    from .transport import weighted as transport

    require(feature in ("low_units", "low_total", "unit"), "unknown coordinate")
    if features is None:
        features = 4 if (("pairs" in tree) if tree is not None else feature == "low_units") else 3
    point = point or fit(
        features=features,
        pins_allowed=pins_allowed,
        history=history,
        feature=feature,
        project=project,
        tree=tree,
        windows=windows,
        horizon=horizon,
        minority_only=minority_only,
    )
    point = tuple(map(rational, point))
    require(len(point) in (3, 4) and (len(point) == 3 or feature == "low_units"), "bad mass point")
    if tree is None:
        score, tree = sweep(
            point,
            pins_allowed=pins_allowed,
            build=True,
            feature=feature,
            project=project,
            windows=windows,
            horizon=horizon,
            minority_only=minority_only,
        )
    else:
        require(("pairs" in tree) == (len(point) == 4), "different tree dimension")
        score = fixed_cost(tree, feature, project)(point)
        tree = reprice_tree(tree, point, feature, project)
    require(score <= 1, f"unclosed obligation: {score}")
    names = ["m", "degree3", feature]
    pairs = pairs or catalog()
    projection = learn() if project else None
    if len(point) == 4:
        from .discover import layer_pattern, simplify

        names.append("degree4")
        tree["routes"] = routes(pairs)
        tree["layer"] = simplify(layer_pattern("weighted"), depth=1)["rule"]
        if project:
            projection = [projection, learn(3, 1), learn(2, 2)]
    return dict(
        format=FORMAT,
        profile="weighted",
        tree=tree,
        pairs=pairs,
        projection=projection,
        accounting=transport(),
        point=dict(zip(names, map(str, point), strict=True)),
    )
