"""Independent exact replay for the weighted incidence search.

The checker sees only observed classes, signed pins and a worst-case
witness on each side. It expands the classes from scratch, enumerates
possible retired supports and redoes all pricing with exact rationals.
"""

from functools import lru_cache
from itertools import combinations_with_replacement

from vcsp.core import fields, integer, rational, require
from vcsp.pattern import action, template
from verifier.v2.fold import check_catalog, decode, domain

from .local import analyze, verify
from .packing import allocations, crossings, external_incidences
from .transport import packing, routing
from .transport import replay as check_transport

LIMIT = 7
START = 8


def classes(limit=LIMIT):
    states = {}
    for d in range(3, limit):
        for positive in range((d + 1) // 2, d):
            for widths in combinations_with_replacement((1, 2, 3), positive):
                for rest in combinations_with_replacement((1, 2, 3), d - positive):
                    if (widths + rest).count(1) > 1:
                        continue
                    u = 1 if 1 in widths else -1 if 1 in rest else 0
                    states[positive, d - positive, u, widths.count(2), rest.count(2)] = (widths, rest)
    # For larger degrees the minority count saturates at floor(limit/2).
    rays = [(6, 1), (5, 2), (4, 3)] if limit == 7 else [(7, 1), (6, 2), (5, 3), (4, 4)]
    for p, n in rays:
        states[p, n, 0, 0, 0] = None
    return states


@lru_cache(None)
def validate_split(p, n, actions):
    require(actions == ((1,), (-1,)) or actions == ((1,), (-1, -2)), "unknown action grammar")
    if len(actions[1]) == 1:
        return
    heads = [[1]] * p + [[-1, 2]] + [[-1]] * (n - 1)
    pattern = template(
        "weighted",
        [["or", h, str(i)] for i, h in enumerate(heads)],
        [1],
        widths={str(i): [0, None] for i in range(p + n)},
    )
    checked = analyze(pattern, [action(pattern, row) for row in actions])
    require(checked["equivalent"], "excluded optimum at a boundary")


@lru_cache(None)
def possibilities(
    key,
    widths,
    plus,
    forced,
    cap,
    every_unit,
    covered,
    feature,
    projection,
    bound=None,
    extended=False,
    contact=None,
    marked=False,
    unpriced=False,
    windows=(),
    horizon=9,
):
    """Finite overapproximation for one call. No proposed allocation,
    fitted parameter or concrete training instance enters here.
    """
    p, n, unit, _, _ = key
    deg = p + n
    observed = {}
    edge = None
    if contact:
        if len(contact) == 4:
            edge = contact
        elif contact[0] == 0:
            observed = dict(zip((True, False), contact[1].split("/"), strict=True))
        else:
            observed[contact[0] == 1] = contact[1]
    removed = observed.get(plus)
    reduced = observed.get(not plus)
    chosen_four = forced and cap == 4 and removed in ("unit", "free", "rare", "port4")
    if widths is None:
        require(not forced, "cannot inspect a truncated side")
        deleted = p if plus else n
        nonunit = deleted - 1
        unavailable = contacts = new_units = 0
        inside, grant = deleted, 0
    else:
        yes, no = widths if plus else widths[::-1]
        deleted = len(yes) + no.count(1)
        unavailable = int(unit != 0)
        nonunit = len(yes) - yes.count(1)
        inside = nonunit
        contacts = sum(w - 1 for w in yes)
        new_units = no.count(2)
        # Discarded old units only get charged when previously counted.
        if feature == "low_units" and deg == 4 and n == 1 and unit == -1:
            nonunit += 1
        # A binary becoming a unit earns credit if its eventual surviving
        # sign is counted. Test failure excludes uncounted binary origins.
        known = reduced in ("free", "unit", "triple", "triple_unit")
        grant = new_units if known or covered or feature != "low_units" else 0
        if reduced == "mixed":
            grant = 1
        if extended or not forced:
            nonunit += grant
        if forced:
            require(not plus and len(yes) == 1 and yes[0] > 1, "no nonunit witness")
            # A separate position containing the opposite port exists.
            deleted += 1
    old = int(deg == 3) + int(forced and not chosen_four)
    effects = set()
    quartic = int(deg == 4) + int(chosen_four)
    binary = yes.count(2) if widths is not None else 0
    free = binary if removed == "free" else 0
    last_sign = False
    conflict = (every_unit and new_units > 0) or reduced in ("unit", "triple_unit")
    if edge:
        side, orientation, has_unit, other_mark = edge
        if (side == 1) == plus:
            free = int(not has_unit)
            last_sign = orientation == -1
            conflict |= other_mark
        else:
            conflict |= has_unit
            free = binary if not other_mark else 0

    def retain(d, triples, fours, drop_credit=0, refund=0):
        separate = feature != "unit" and cap >= 5
        if deg <= 4 or not separate:
            row = (-d, triples - old, nonunit - d + refund)
            effects.add(row + (fours - quartic,) if extended else row)
        if separate:
            row = (-d, triples - old, 0)
            effects.add(row + (fours + drop_credit - quartic,) if extended else row)

    stop = integer(horizon, 8, 10) + 1 if extended else START
    for d in range(deleted, stop):
        exact = d == deleted and widths is not None and not forced
        if exact and new_units and every_unit:
            continue
        for erased in range(deleted, d + 1):
            if not forced and removed in ("rare", "mixed"):
                # The other three incidences retire. A binary on the
                # opposite sign would already have matched the equal
                # tail layer. Only long positions may overlap here.
                if erased == deleted or erased - deleted + yes.count(3) < 3:
                    continue
            # Charge a lost label to either a full support in erased
            # slots or an internal join. Never to both.
            available = erased - unavailable
            hidden = (
                available
                if available >= START
                else (packing(available) if bound is None else bound[available])
            )
            protected = (
                (deg <= 4 or projection)
                and (extended or widths is not None)
                and erased == deleted
                and not forced
            )
            if protected:
                # The retired positions are a subset of the pivot's
                # incidences. At higher degree a swallowed triple would
                # have matched the checked common-literal projection.
                hidden = 0
            joins = d - erased
            if extended and not forced and erased - deleted < 2:
                if cap == 3:
                    hidden = 0
                    if last_sign:
                        continue
                if conflict:
                    # The pair of equal/opposite units must be retired
                    # together or joined before nonunit eliminations.
                    if not joins:
                        continue
                    joins -= 1
            if extended:
                # A cut on <=8 positions with only one external name
                # could have been replaced by a unary table. Each
                # external lost name needs a fixation or a live join.
                cross = 0
                if erased >= 2 and not forced:
                    cross = max(0, crossings(windows, erased) - joins - int(deleted < deg))
                if cap == 3 and cross:
                    continue
                # A complete support cannot be contained in the
                # one-sign block. Either the pair test or a common
                # literal would have shortened the parent before this.
                restricted = inside if deg <= 4 or projection else 0
                for n3, n4, nonunits, external in allocations(
                    available, restricted, marked and cap == 4, cap
                ):
                    if n3 > hidden:
                        continue
                    if cap == 3 and not forced:
                        # Every neighbour is distinct even across the
                        # two sides. Collision of the shortened binary
                        # with an old unit loses one more variable.
                        if n3 + joins - int(bool(conflict)) < contacts:
                            continue
                    needed = 0
                    if not forced and cap <= 5:
                        # The complete neighbourhood may include
                        # unchanged positions on the opposite side.
                        rest = tuple(w for w in no if w > 1)
                        needed = external_incidences(windows, erased, deg, unavailable, n3 + n4, rest)
                        if cap == 3 and needed > joins:
                            continue
                    if (
                        not forced
                        and removed in ("mixed", "rare")
                        and n4 < (1 if removed == "mixed" else binary)
                    ):
                        continue
                    surplus = 0
                    if widths is not None:
                        # The nonunit slots already counted may also
                        # witness shared incidences. Only add the excess.
                        surplus = max(0, max(nonunits - inside, external) - grant)
                    if cap == 3 and not forced:
                        # At least one nonunit outside the entire star
                        # is needed for each complete triple. Count one
                        # such slot, allowing sharing. Each unit-free
                        # incident name with a live elimination also
                        # frees one join from the unit budget.
                        surplus = max(surplus, int(n3 > 0)) + max(0, free - n3)
                    if (
                        cap == 4
                        and not forced
                        and erased == deleted
                        and removed == "triple"
                        and binary == 1
                        and not grant
                    ):
                        surplus += 1
                    if chosen_four and d == deleted:
                        surplus += 1
                    credit = transitions = 0
                    if cap == 5 and not forced:
                        # Count every possible lost five generously.
                        # A marked five needs a distinct external unit.
                        # No other support may use that position.
                        fives = 0
                        for k in range(1, available - n3 - n4 + 1):
                            if available < 5:
                                continue
                            if marked and (
                                available - k < 4 or available - restricted - k < int(n3 + n4 > 0)
                            ):
                                continue
                            fives = k
                        absorbed = 2 * n3 + 3 * n4 + 3 * joins + 4 * fives
                        if not projection and deg == 5:
                            absorbed += n3 + n4
                        surviving = max(cross, contacts - absorbed, binary - n3 - n4 - joins - fives)
                        if marked and removed == "free":
                            transitions = max(0, binary - n3 - n4 - joins)
                        surviving = max(surviving, needed - 3 * joins - 5 * fives)
                        credit = max(0, surviving - transitions)
                    for j4 in range(joins + 1 if cap == 4 else 1):
                        j3 = joins - j4
                        if cap == 4 and not forced:
                            if removed in ("triple", "triple_unit") and n3 + j3 < 1:
                                continue
                            if removed == "port3" and n3 + j3 < contacts:
                                continue
                            covered_slots = 2 * n3 + 3 * n4 + j3 + 2 * j4
                            transitions = max(cross, contacts - covered_slots, binary - n3 - n4 - joins)
                            transitions = max(transitions, needed - j3 - 2 * j4)
                        # Choose j4 to be the actual live four losses and
                        # charge unused joins as triples. Each of these
                        # fours, full losses and surviving 4->3 moves,
                        # started with a separate non-counted unit.
                        extra = (n4 + j4 + transitions) if unpriced else 0
                        retain(d, transitions - n3 - j3, -transitions - n4 - j4, credit, surplus + extra)
                continue
            limit = hidden + joins
            if cap == 3 and not forced and limit < contacts:
                continue
            # The three-coordinate variant uses only the number
            # of hidden triples. In at most four slots there can be
            # at most one hidden support of either degree.
            change = -limit
            if cap <= 4 and not forced and available <= 4:
                candidates = []
                for i in range(hidden + 1):
                    for j in range(joins + 1):
                        swallowed = 2 * i + 3 * (hidden - i)
                        joined = j + 2 * (joins - j)
                        births = max(0, contacts - swallowed - joined)
                        candidates.append(births - i - j)
                change = min(candidates)
            retain(d, change, 0)
    # For larger d, the parent injection and one disappearing variable
    # per live join give loss <= d. Old units lose <= d-nonunit slots.
    # A further deletion multiplies this bound by 1/(q*A*U) <= 1.
    retain(stop, -stop + (unavailable if extended else 0), 0)
    return frozenset(effects)


def validate_pairs(catalog):
    count, shortened = check_catalog(catalog)
    for k in domain():
        heads = k.split()
        if len(heads) > 4:
            continue
        rule = catalog["rules"][k]
        require(rule["minimum"] < len(heads), "unhandled adjacent pair")
        require(sum("0" not in row for row in heads) >= 2, "too few nonunit positions")
        if rule["minimum"] == len(heads) - 1:
            require(
                sorted(i for g in rule["groups"] for i in g) == list(range(len(heads))),
                "a one-drop projection lost external supports",
            )
    return count, shortened


def validate_routes(catalog, routes):
    """Reconstruct every strict grouping directly from the checked catalog.

    The private names may be lost even on paths with live outputs.
    All other names are in the opaque tails and pass through untouched.
    No additional loss is possible when the whole call drops one slot:
    an external name has at least three, and no cleanup join remains.
    """
    expected = {key for key, rule in catalog["rules"].items() if rule["minimum"] < len(key.split())}
    require(type(routes) is dict and set(routes) == expected, "incomplete projection routing")
    for key in expected:
        fold = catalog["rules"][key]
        rows = [["or", decode(h, 1), str(i)] for i, h in enumerate(key.split())]
        emit = [["or", decode(h, 3), ids] for h, ids in zip(fold["heads"], fold["groups"], strict=True)]
        rule = dict(pattern=dict(rows=rows), actions=[dict(pin=[], keep=[], emit=emit)])
        part = routes[key]
        require(
            routing(rule, "variable", part) == 0 and set(part.get("paid", [])) <= {1, 2},
            "projection loses a boundary name",
        )
        require(len(part["retired"]) <= len(rows) - len(emit), "too many retired positions")
    return len(expected)


def validate_accounting(doc):
    """Discharge the premises of the generic bound at a branch parent.

    Normalization supplies a distinct containing position for every
    variable. The complete pair test excludes the requested union.
    The only live joins that can lose a variable are contractions of
    the two opposite occurrences of one private name.
    """
    proof = check_transport(doc)
    require(
        proof["status"] == "verified"
        and proof["profile"] == "weighted"
        and proof["probe"] == ["variable", 1, None]
        and proof["degree"] == 3
        and proof["live_rate"] == proof["tail_rate"] == 1
        and len(proof["full"]) == START
        and doc["sample"] is None,
        "wrong support claim",
    )
    require(
        all(g["limit"] <= 4 for g in doc["guards"]), "pair absence has not been established for this limit"
    )
    (join,) = doc["rules"]
    p = join["pattern"]
    require(
        p["private"] == [1]
        and p["weights"] == "*"
        and len(p["rows"]) == 2
        and len(p["tails"]) == 2
        and all(r == [0, None] for r in p["tails"].values())
        and sorted(h for _, h, _ in p["rows"]) == [[-1], [1]],
        "incomplete contraction surface",
    )
    (a,) = join["actions"]
    require(
        not a["keep"] and a["emit"] in ([["or", [], [0, 1]]], [["or", [], [1, 0]]]),
        "missing live contraction",
    )
    return tuple(proof["full"])


def literal_deletions(projection, extended):
    if projection is None:
        return
    need = {(2, 1), (2, 2), (3, 1)} if extended else {(2, 1)}
    for item in projection if extended else [projection]:
        verify(item)
        rule = item["pattern"]
        require(
            rule["profile"] == "weighted" and rule["weights"] == "*" and rule["private"] == [1],
            "not a universal soft projection",
        )
        rows = rule["rows"]
        p = sum(body == [1, 2] for _, body, _ in rows)
        n = len(rows) - p
        require(
            (p, n) in need
            and [body for _, body, _ in rows] == [[1, 2]] * p + [[-1, 2]] * n
            and len(rule["tails"]) == p + n
            and all(v == [0, None] for v in rule["tails"].values()),
            "missing orientation or restricted tail",
        )
        need.remove((p, n))
        (change,) = item["actions"]
        ([op, head, group],) = change["emit"]
        (i,) = group
        require(
            not change["pin"]
            and sorted(change["keep"] + [i]) == list(range(p + n))
            and op == "or"
            and head == [rows[i][1][0]],
            "expected literal deletion",
        )
    require(not need, "unhandled hidden label")


def shared_tail(rule):
    """A complete refusal forbids two binary slots on the same
    literal with opposite partners. The local equality is checked on
    all assignments, so any nonnegative residual costs may be retained.
    """
    verify(rule)
    p = rule["pattern"]
    require(
        p["profile"] == "weighted"
        and p["weights"] == "layer"
        and not p["private"]
        and p["rows"] == [["or", [1], "shared"], ["or", [-1], "shared"]]
        and p["tails"] == {"shared": [0, None]},
        "incomplete common-layer test",
    )
    (step,) = rule["actions"]
    (out,) = step["emit"]
    require(
        not step["pin"] and not step["keep"] and out[:2] == ["or", []] and out[2],
        "expected one output carrying only the shared tail",
    )


def outcomes(direction, key, universe, cap, marked, covered):
    """Image of the observation on the possible neighbouring classes."""
    require(cap in (3, 4, 5) and sum(key[:2]) == cap, "observation at the wrong degree")
    if direction == "port":
        require(cap == 4 and universe[key][1] == (3,), "no solitary long position")
        return {"port3", "port4"}
    require(type(direction) is int and abs(direction) <= 1, "unknown group")
    if direction == 0:
        require(cap < 5, "joint observation not in this grammar")
        return {
            a + "/" + b
            for a in outcomes(1, key, universe, cap, marked, covered)
            for b in outcomes(-1, key, universe, cap, marked, covered)
        }
    count = universe[key][int(direction < 0)].count(2)
    require(count > 0, "empty group")
    labels = set()
    for neighbour, widths in universe.items():
        degree = sum(neighbour[:2])
        if degree > cap or (degree == cap and marked and not neighbour[2]):
            continue
        for entries in widths:
            if 2 not in entries:
                continue
            if cap == 4 and degree == 4 and len(entries) == 1:
                if not covered:
                    labels.add("rare")
            elif cap == 4 and degree == 3:
                labels.add("triple_unit" if neighbour[2] else "triple")
            else:
                labels.add("unit" if neighbour[2] else "free")
    if "rare" in labels and count > 1:
        labels.add("mixed")
    return labels


def bindings(test, key, universe, extended, cap, every, marked, covered):
    """Expand a complete observation. Test failure is not inherited across calls."""
    if "probe" in test:
        fields(test, "star", "probe", "alternatives")
        direction = test["probe"]
        require(extended, "unexpected observation")
        pending = outcomes(direction, key, universe, cap, marked, covered)
        for variant in test["alternatives"]:
            fields(variant, "result", "pins", "worst")
            label = variant["result"]
            require(label in pending, "unreachable or repeated observation")
            pending.remove(label)
            pins = tuple(map(tuple, variant["pins"]))
            require(all(type(v) is int for row in pins for v in row), "invalid literal")
            validate_split(key[0], key[1], pins)
            yield key, pins, (direction, label), variant["worst"]
        require(not pending, "observation does not cover all inputs")
        return
    if "inspect" not in test:
        fields(test, "star", "pins", "worst")
        pins = tuple(map(tuple, test["pins"]))
        require(all(type(v) is int for row in pins for v in row), "invalid literal")
        validate_split(key[0], key[1], pins)
        yield key, pins, None, test["worst"]
        return
    fields(test, "star", "inspect", "alternatives")
    sign = test["inspect"]
    require(
        extended and cap == 3 and type(sign) is int and abs(sign) == 1 and 2 in universe[key][int(sign < 0)],
        "no such binary contact",
    )
    # We include even previously refused neighbour classes. This gives
    # a slight overapproximation and makes any binary of this sign safe.
    pending = {
        (other, side, at_root, at_other)
        for other, widths in universe.items()
        if other[0] + other[1] == 3 and (not every or other[2])
        for side in (-1, 1)
        if 2 in widths[int(side < 0)]
        for at_root in (False, True)
        if not at_root or 2 in universe[key][int(sign > 0)]
        for at_other in (False, True)
        if not at_other or 2 in widths[int(side > 0)]
    }
    for case in test["alternatives"]:
        fields(case, "other", "side", "marked", "focus", "worst")
        other, side = tuple(case["other"]), case["side"]
        at_root, at_other = case["marked"]
        require(
            all(type(v) is int for v in (*other, side))
            and type(at_root) is type(at_other) is bool
            and (other, side, at_root, at_other) in pending,
            "invalid or repeated contact",
        )
        pending.remove((other, side, at_root, at_other))
        if integer(case["focus"], 0, 1):
            pivot, contact = other, (side, sign, bool(key[2]), at_other)
        else:
            pivot, contact = key, (sign, side, bool(other[2]), at_root)
        yield pivot, ((1,), (-1,)), contact, case["worst"]
    require(not pending, "uncovered neighbour")


def replay_weighted(doc):
    fields(doc, "format", "profile", "point", "tree", "pairs", "projection", "accounting")
    require(doc["profile"] == "weighted" and doc["format"] == "vcsp-policy-1", "unknown policy")
    extended = "degree4" in doc["point"]
    (feature,) = set(doc["point"]) - {"m", "degree3", "degree4"}
    require(
        feature in ("unit", "low_units", "low_total") and (not extended or feature == "low_units"),
        "unsupported counter",
    )
    q, a, u = (rational(doc["point"][k]) for k in ("m", "degree3", feature))
    projection = doc["projection"]
    literal_deletions(projection, extended)
    require(q > 1 and 0 < a <= 1 and 0 < u <= 1 and q * a * u >= 1, "mass induction")
    pairs = validate_pairs(doc["pairs"])
    bound = validate_accounting(doc["accounting"])
    guards = [1 / (q * a * u), 1 / (q * a**2 * u**2)]
    tree = doc["tree"]
    graph = {}
    windows = ()
    if extended:
        from .edge import check
        from .interfaces import conditions

        fields(
            tree,
            "phases",
            "terminal",
            "pairs",
            "layer",
            "interfaces",
            "horizon",
            *(["routes"] if "routes" in tree else []),
        )
        shared_tail(tree["layer"])
        integer(tree["horizon"], 8, 10)
        windows = conditions(tree["interfaces"])
        graph = check(tree["pairs"], q, a, u)
        guards.append(rational(graph["maximum"]))
        b = rational(doc["point"]["degree4"])
        require(0 < b <= 1 and a <= b * b, "invalid degree-to-price order")
    else:
        fields(tree, "phases", "terminal")
    if "routes" in tree:
        active = validate_routes(doc["pairs"], tree["routes"])
    else:
        active = sum(len(key.split()) <= 4 for key in domain())
        guards.append(1 / (q * a**3 * u**2))
    require(max(guards) <= 1, "projection or induction too expensive")

    @lru_cache(None)
    def cost(v):
        value = q ** v[0] * a ** v[1] * u ** v[2]
        return value * b ** v[3] if extended else value

    universe = classes(LIMIT + extended)
    space = universe.copy()
    lines = []
    terms = observed = probes = 0
    require(type(tree["phases"]) is list and type(tree["terminal"]) is list, "expected policy lists")
    for section in tree["phases"]:
        fields(section, "cap", "units", "covered", "tests", *(["marked", "unpriced"] if extended else []))
        require(space and type(section["tests"]) is list and section["tests"], "empty phase")
        cap = max(k[0] + k[1] for k in space)
        every = all(key[2] for key in space)
        covered = not any(
            k[0] + k[1] == 4 and k[1] == 1 and (2 in space[k][1] if extended else k[2] != -1) for k in space
        )
        marked = extended and all(k[2] for k in space if k[0] + k[1] == cap)
        unpriced = extended and cap == 4 and all(k[:3] == (3, 1, -1) for k in space if k[0] + k[1] == 4)
        if extended:
            require(section["marked"] is marked, "unsupported maximum-degree observation")
            require(section["unpriced"] is unpriced, "unjustified refund for degree-four units")
        require(section["covered"] is covered, "unsupported unit credit")
        require(integer(section["cap"]) == cap and section["units"] is every, "unsupported prior refusal")
        for record in section["tests"]:
            key = tuple(record["star"])
            require(all(type(v) is int for v in key) and key in space, "unreachable or repeated test")
            space.pop(key)
            choices = []
            for pivot, pins, contact, worst in bindings(
                record, key, universe, extended, cap, every, marked, covered
            ):
                observed += int("inspect" in record)
                probes += int("probe" in record)
                require(type(worst) is list and len(worst) == 2, "missing side")
                combined = 0
                for i, row in enumerate(pins):
                    cases = possibilities(
                        pivot,
                        universe[pivot],
                        i == 0,
                        len(row) == 2,
                        cap,
                        every,
                        covered,
                        feature,
                        projection is not None,
                        bound,
                        extended,
                        contact,
                        marked,
                        unpriced,
                        windows,
                        tree.get("horizon", 9),
                    )
                    terms += len(cases)
                    effect = tuple(worst[i])
                    require(all(type(v) is int for v in effect) and effect in cases, "invalid extreme point")
                    price = max(map(cost, cases))
                    require(price == cost(effect), f"worse effect omitted at {key} {pivot} {contact} {i}")
                    combined += price
                require(combined <= 1, f"price exceeded at {key}")
                choices.append(combined)
            lines.append((max(choices), key))
    terminal = list(map(tuple, tree["terminal"]))
    require(
        all(type(v) is int for row in terminal for v in row) and sorted(space) == terminal,
        "uncovered signature",
    )
    for key, widths in space.items():
        if extended:
            require(
                widths is not None and sum(key[:2]) == 3 and sum(w > 1 for side in widths for w in side) == 2,
                "terminal not a graph of two-position options",
            )
        else:
            require(
                widths is not None and sum(w - 1 for side in widths for w in side) <= 2,
                "terminal can have more than two neighbours",
            )
    worst = max([v for v, _ in lines] + guards)
    return dict(
        status="verified",
        scope="all-inputs",
        profile="weighted",
        parameter="m",
        q=str(q),
        maximum=str(worst),
        classes=len(lines) + len(terminal),
        tests=len(lines),
        terminal=len(terminal),
        side_effects=terms,
        neighbours=observed,
        probes=probes,
        terminal_bound=graph,
        pairs=list(pairs),
        enabled_pairs=active,
        retired_capacity=list(bound),
        assumptions=[],
        tight=[list(k) for v, k in lines if v == worst],
    )
