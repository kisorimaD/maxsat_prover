"""Learn a one-literal simplification of open incident triples.

No side is prescribed. Enumerate literal removals and retain exactly
those that preserve every boundary optimum for all positive weights.
"""

from functools import lru_cache

from .local import obligations
from .pattern import action, template


def neighbourhood(p, n, shared):
    """Expose the same additional literal in a chosen subset of slots."""
    tags = "abcdefghijklmnopqrstuvwxyz"[: p + n]
    return template(
        "weighted",
        [["or", [1 if i < p else -1] + ([2] if i in shared else []), t] for i, t in enumerate(tags)],
        [1],
        widths={t: [0, None] for t in tags},
    )


@lru_cache(None)
def extensions(p, n):
    """All two-sided covers after revealing one literal on the negative side.

    The positive arm is kept fixed. Try each value of the port, as
    well as leaving it free. The local search decides if a pin is legal.
    """
    pattern = neighbourhood(p, n, [p])
    actions = [action(pattern, row) for row in ((1,), (-1,), (-1, 2), (-1, -2))]
    required, missing = obligations(pattern, actions)
    if missing is not None:
        return ()
    return tuple(
        ((1,), tuple(choice["pin"]))
        for i, choice in enumerate(actions[1:], 1)
        if all(row & (1 | (1 << i)) for row in required)
    )


def learn(p=2, n=1):
    from .discover import simplify

    pattern = neighbourhood(p, n, range(p + n))
    return simplify(pattern, depth=1)["rule"]
