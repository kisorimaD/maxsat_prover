"""Compile failed existential tests into a lower bound on a block boundary.

Only cardinalities enter. No variable polarity, weight or rule identity
is part of this implication. A boundary is a pair (outside names, dirty
positions). Keep the joint alternatives, even if neither coordinate is
forced individually.
"""

from functools import lru_cache

from .pattern import window_key
from .windows import examples, parse_constraints


@lru_cache(maxsize=4096)
def alternatives(tests, r0, r1, lo, hi, ports=None, dirty=None):
    """Minimum feasible points of the residual upward-closed conditions.

    Split the size range at each change of the active tests. For any
    fixed number of dirty positions, all remaining conditions on the
    number of outside names are lower bounds. Only a threshold crossing
    can improve one. No dependence on the magnitude of the caps.
    """
    pairs = set()
    for r in range(r0, r1 + 1):
        relevant = [(a, b, p, d) for x, y, a, b, p, d in tests if x <= r <= y]
        ends = {hi} | {k for a, b, _, _ in relevant for k in (a - 1, b) if lo <= k <= hi}
        for size in ends:
            active = [(p, d) for a, b, p, d in relevant if a <= size <= b]
            if not active:
                return ((0, 0),)
            for t in {1} | {d + 1 for p, d in active if d is not None}:
                if t > size or dirty is not None and t > dirty:
                    continue
                required = [p for p, d in active if d is None or t <= d]
                if None in required:
                    continue
                n = max(required, default=0) + 1
                if ports is None or n <= ports:
                    pairs.add((n, t))
    result = []
    for n, t in sorted(pairs):
        if not result or t < result[-1][1]:
            result.append((n, t))
    return tuple(result)


def certificate(tests, block, sample=None):
    """Optionally test whether all negative premises hold on a real input."""
    constraints = parse_constraints(tests)
    options = alternatives(constraints, *window_key(block))
    lower = None
    if options:
        lower = dict(
            ports=min(n for n, _ in options),
            dirty=min(t for _, t in options),
            incidences=min(map(max, options)),
        )
    evidence = None
    if sample is not None:
        evidence = dict(
            input=sample.data(),
            matches=[next(examples(sample, test["window"]), None) for test in tests],
        )
    return dict(
        format="vcsp-boundary-1",
        tests=tests,
        block=block,
        alternatives=list(map(list, options)),
        lower=lower,
        sample=evidence,
    )
