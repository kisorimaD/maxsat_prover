"""Verify short conditional rewrite paths before they are fused into a rule.

All states are expressed over the *original* names, weights and tail flags.
Even for mutually redundant arms require each arm's projected cost to be
identical before and after each edit. The union is checked separately.
"""

from collections import Counter

from vcsp.core import require

from .local import check_syntax, cost_rows
from .steps import canonical


def rows(p, a):
    out = Counter((p["rows"][i][0], tuple(p["rows"][i][1]), (i,)) for i in a["keep"])
    out.update((op, tuple(h), tuple(sorted(g))) for op, h, g in a["emit"])
    return out


def edit(before, after):
    """Check that the change is one deletion, one shortening or one join."""
    old = list((before - after).elements())
    new = list((after - before).elements())
    if not new:
        require(len(old) == 1, "expected deletion of one position")
        return
    require(len(new) == 1 and len(old) in (1, 2), "expected a single elementary edit")
    op, head, group = new[0]
    require(all(gate == op for gate, _, _ in old), "operator changed during refinement")
    require(tuple(sorted(i for _, _, g in old for i in g)) == group, "different source positions")
    if len(old) == 1:
        previous = old[0][1]
        require(
            any(previous[:i] + previous[i + 1 :] == head for i in range(len(previous))),
            "expected one shorter head",
        )
    else:
        pool = {x for _, h, _ in old for x in h}
        require(set(head) <= pool and len(set(map(abs, head))) == len(head), "invalid joined head")


def check_paths(pattern, actions, paths):
    require(len(paths) == len(actions) and all(type(p) is list and p for p in paths), "missing arm history")
    for path, final in zip(paths, actions, strict=True):
        require(canonical(path[-1]) == canonical(final), "history does not end at selected arm")
        require(check_syntax(pattern, path), "history leaves the output language")
        first = path[0]
        require(
            first["keep"] == list(range(len(pattern["rows"])))
            and all(not ids for _, _, ids in first["emit"]),
            "expected a pin with optional tests",
        )
        previous = rows(pattern, first)
        for a in path[1:]:
            require(a["pin"] == first["pin"], "pins changed during refinement")
            current = rows(pattern, a)
            edit(previous, current)
            previous = current
        if len(path) == 1:
            continue
        for _, _, values in cost_rows(pattern, path):
            require(
                all(value == values[0] for value in values), "an individual arm changed cost on the boundary"
            )
