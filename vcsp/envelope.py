"""Candidate effects from local support inequalities.

The ordinary coordinates are m, degree3, unit. A fourth, optional
coordinate counts degree4. A one-edge observation can reveal another
star, and allow either endpoint to be selected before branching.
"""

from functools import lru_cache

from .guards import extensions
from .packing import WINDOWS, external_count, external_uses, inventory
from .stars import CUT, RAY, alphabet
from .transport import capacity


def occupied(e):
    return capacity(e, 3, 4)


@lru_cache(maxsize=2048)
def maximal(options):
    picked = []
    for row in sorted(options, key=lambda k: (-k[0], *k[1:])):
        # Sorted by decreasing first exponent and increasing others.
        # No later row can dominate an earlier one.
        if len(row) == 4:
            _, a, u, b = row
            for _, x, y, z in picked:
                if x <= a and y <= u and z <= b:
                    break
            else:
                picked.append(row)
        elif not any(old[1] <= row[1] and old[2] <= row[2] for old in picked):
            picked.append(row)
    return tuple(sorted(picked))


@lru_cache(None)
def side(key, ctx, sign, extra, feature, project, extended=False, contact=None):
    p, n, u, b, c = key
    windows = ctx[5] if len(ctx) > 5 else WINDOWS
    top, all_units, no_rare = ctx[:3]
    near = p if sign == 1 else n
    binary = b if sign == 1 else c
    opposite = c if sign == 1 else b
    ray = p + n == RAY + extended
    direct = near + (u == -sign) + extra
    touched = near - (u == sign)
    adjacent = 2 * touched - binary
    fixed = (p + n == 3) + extra
    four = int(p + n == 4)
    eligible = feature == "low_units"
    guaranteed = opposite if no_rare or not eligible else 0
    counted = abs(u) - int(eligible and (p, n, u) == (3, 1, -1))
    probe = contact and len(contact) == 2
    edge = top == 3 and contact and len(contact) > 2
    satisfied = shortened = None
    if probe:
        if contact[0] == 0:
            satisfied, shortened = contact[1].split("/") if sign == 1 else contact[1].split("/")[::-1]
        elif contact[0] == sign or (contact[0] == "port" and sign == -1):
            satisfied = contact[1]
        else:
            shortened = contact[1]
    if shortened and shortened not in ("port3", "port4"):
        guaranteed = 0 if shortened == "rare" else 1 if shortened == "mixed" else opposite
    wide4 = satisfied == "port4" or (
        top == 4 and binary == 1 and near == 1 and satisfied in ("unit", "free", "rare")
    )
    if extra and wide4:
        fixed -= 1
        four += 1
    rare = satisfied in ("rare", "mixed")
    nonunit = near - 1 if ray else touched + (guaranteed if extended or not extra else 0) + abs(u) - counted
    exposed_pure = edge and contact[0] == sign and contact[1] < 0
    collision = (
        (opposite and all_units)
        or (edge and contact[0] != sign and contact[2])
        or shortened in ("unit", "triple_unit")
    )
    free = binary if satisfied in ("free", "triple") else 0
    if edge:
        if contact[0] == sign:
            free = int(not contact[2])
            collision |= bool(contact[3])
        elif not contact[3]:
            free = binary
    options = set()

    def add(d, triple, units, quartic, high_credit=0):
        high = top >= 5 and feature != "unit"
        if not high or p + n <= 4:
            options.add((-d, triple, units, quartic) if extended else (-d, triple, units))
        if high:
            options.add((-d, triple, 0, quartic + high_credit) if extended else (-d, triple, 0))

    stop = (ctx[6] + 1 if len(ctx) > 6 else 10) if extended else CUT
    add(stop, -stop - fixed + (abs(u) if extended else 0), nonunit - stop, -four)
    for d in range(direct, stop):
        exact = d == direct and not extra and not ray
        if exact and opposite and all_units:
            continue
        for e in range(direct, d + 1):
            # A last sign disappears. Its three remaining positions
            # must all retire. Neither sign can occur in another
            # binary here after the repeated-tail and duplicate tests.
            if rare and not extra and e - direct < max(1, 3 - touched + binary):
                continue
            space = e - abs(u)
            complete = occupied(space)
            # If no further positions retired, the parent pair test or
            # the open common literal projections exclude full supports.
            smaller = not extra and (extended or not ray) and e == direct and (p + n <= 4 or project)
            if smaller:
                complete = 0
            live = d - e
            if extended and top == 3 and not extra and e < direct + 2:
                # A triple has at most one position in common with the
                # pivot. A disappearing last sign retires the other two.
                if exposed_pure:
                    continue
                complete = 0
            if extended and not extra and e < direct + 2 and collision:
                # An old unit and a newly exposed unit have to join,
                # without losing a variable, or retire together.
                live -= 1
                if live < 0:
                    continue
            if extended:
                # Failure of the one-port projection leaves at least two
                # external names in any retired set of size 2..8. Exempt
                # the assigned name only if it can have a live occurrence.
                cut = max(0, external_count(windows, e) - int(direct < p + n) - live) if not extra else 0
                if top == 3 and cut:
                    continue
                reserve = top == 4 and ctx[3]
                inside = touched if p + n <= 4 or project else 0
                for th, fo, shared, clash in inventory(space, inside, reserve, top):
                    # In a cubic parent every contact loses a distinct
                    # name. A collision on the shortened side takes
                    # another triple below the minimum degree, on a
                    # separate position by the same pair refusal.
                    if th > complete or (top == 3 and not extra and th + live < adjacent + bool(collision)):
                        continue
                    refund = 0 if ray else max(0, shared - touched - guaranteed, clash - guaranteed)
                    if top == 3 and not extra:
                        # Every lost triple has two slots outside the
                        # pivot; at most one is unary. A free contact
                        # lost on a live join uses no old or exposed unit.
                        refund = max(refund, int(th > 0))
                        refund += max(0, free - th)
                    if (
                        top == 4
                        and not extra
                        and e == direct
                        and satisfied == "triple"
                        and binary == 1
                        and not guaranteed
                    ):
                        refund += 1
                    # With just one opposite occurrence of a pinned
                    # four, even a unit there was previously unpriced.
                    if extra and wide4 and d == direct:
                        refund += 1
                    if not extra and rare and fo < (binary if satisfied == "rare" else 1):
                        continue
                    # Consider the pivot together with all hidden
                    # triples and fours, even if some of the pivot's
                    # own positions might survive. A live elimination
                    # needs two live sources, leaving at most k-2 hits
                    # in the retired part for a name of degree k.
                    needed = 0
                    if top <= 5 and not extra:
                        minimum = max(p + n, 1 + th + fo, 5 + abs(u) if th + fo >= 2 else 0)
                        unseen = p + n - direct
                        needed = external_uses(windows, e, 1 + th + fo, minimum, unseen, unseen > opposite)
                        if top == 3 and needed > live:
                            continue
                    visible = strong = 0
                    # Each surviving contact earns one B; at a free
                    # end in a marked phase, a four must become a three.
                    if top == 5 and not extra:
                        high = 0 if space < 5 else space - th - fo
                        if ctx[3]:
                            high = min(high, max(0, space - 4), space - inside - int(bool(th + fo)))
                        consumed = (
                            2 * th
                            + 3 * fo
                            + 3 * live
                            + 4 * high
                            + (th + fo if p + n == 5 and not project else 0)
                        )
                        visible = max(cut, adjacent - consumed, binary - th - fo - high - live)
                        visible = max(visible, needed - 3 * live - 5 * high)
                        if satisfied == "free" and ctx[3]:
                            strong = max(0, binary - th - fo - live)
                            visible = max(visible, strong)
                    for l3 in range(live + 1) if top == 4 else (live,):
                        l4 = live - l3
                        if not extra and satisfied in ("triple_unit", "triple") and th + l3 == 0:
                            continue
                        if not extra and satisfied == "port3" and th + l3 < adjacent:
                            continue
                        born = (
                            max(cut, adjacent - 2 * th - 3 * fo - l3 - 2 * l4, binary - th - fo - live)
                            if not extra and top == 4
                            else strong
                        )
                        if top == 4 and not extra:
                            born = max(born, needed - l3 - 2 * l4)
                        # Every lost four has its own unpriced unit,
                        # including losses with a live output. Spare live
                        # joins can always be assigned to l3 instead.
                        units = nonunit - d + refund + ((fo + born + l4) if ctx[4] else 0)
                        add(d, born - fixed - th - l3, units, -born - four - fo - l4, visible - strong)
                continue
            lost = complete + live
            if top == 3 and not extra and lost < adjacent:
                continue
            gain = 0
            if not extra and top <= 4 and space <= 4:
                full = int(e > direct and space >= 3)
                gain = max(0, adjacent - 3 * full - 2 * live + lost)
            units = guaranteed - counted if exact else nonunit - d
            add(d, gain - fixed - lost, units, 0)
    return maximal(frozenset(options))


def actions(key, extended=False):
    p, n, u, _, _ = key
    if p + n < RAY + extended and n > int(u == -1):
        yield from extensions(p, n)
    else:
        yield ((1,), (-1,))


@lru_cache(None)
def scenarios(key, ctx, pins, feature="low_units", project=True, extended=False, contact=None):
    return tuple(side(key, ctx, row[0], len(row) - 1, feature, project, extended, contact) for row in pins)


BOTH = ((1,), (-1,))


@lru_cache(None)
def probes(key, ctx, direction, feature, project):
    """Partition all binary positions on one side by a shared witness.

    The outcome is observed once before either recursive call. In
    particular two mutually incompatible worst arms cannot be combined.
    """
    top, _, covered, marked = ctx[:4]

    def labels(sign):
        if top == 3:
            return ("unit",) if marked else ("unit", "free")
        if top == 5:
            return ("unit", "free")
        values = ["unit", "triple", "triple_unit"]
        if not marked:
            values.append("free")
        if not covered:
            values.append("rare")
            if key[3 if sign > 0 else 4] > 1:
                values.append("mixed")
        return tuple(values)

    if direction == "port":
        outcomes = ("port3", "port4")
    elif not direction:
        outcomes = tuple(x + "/" + y for x in labels(1) for y in labels(-1))
    else:
        outcomes = labels(direction)
    return tuple(
        (
            label,
            tuple(
                (pins, scenarios(key, ctx, pins, feature, project, True, (direction, label)))
                for pins in actions(key, True)
            ),
        )
        for label in outcomes
    )


@lru_cache(None)
def neighbours(key, ctx, position, feature, project):
    """Enumerate possible other ends of a displayed binary position.

    This is also a complete observation when there are several ways
    to select the binary. The strategy is valid for any one of them.
    """

    def flags(k, side):
        # Also test the opposite binary group at each end. The
        # observation is shared by the two prospective pivots.
        return (False, True) if k[4 if side == 1 else 3] else (False,)

    alternatives = []
    for other in alphabet(RAY + 1):
        if other[0] + other[1] != 3 or (ctx[1] and not other[2]):
            continue
        for side in (-1, 1):
            if not other[3 if side > 0 else 4]:
                continue
            for first in flags(key, position):
                for second in flags(other, side):
                    ends = []
                    for pivot, direction, there, reverse, flag in (
                        (key, position, other, side, first),
                        (other, side, key, position, second),
                    ):
                        info = direction, reverse, bool(there[2]), flag
                        ends.append(scenarios(pivot, ctx, BOTH, feature, project, True, info))
                    alternatives.append((other, side, (first, second), tuple(ends)))
    return tuple(alternatives)
