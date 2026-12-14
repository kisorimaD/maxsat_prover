"""Order hypotheses. Only replay of the full fixed dispatcher can certify one."""

from functools import lru_cache
from itertools import permutations


@lru_cache(None)
def orders(rules, implications):
    # Each implication requires at least one rescue before the expensive rule.
    # An empty result means a cycle or no available rescue. Keep the incumbent.
    return tuple(
        p
        for p in permutations(rules)
        if all(
            any(r in p and p.index(r) < p.index(bad) for r in rescues) for bad, rescues in implications
        )
    )


def contact_orders():
    return orders((2, 1), ())


def restore_policy(template, trials):
    """Only the registered implication licenses the single-contact rescue."""
    import json
    from fractions import Fraction
    from pathlib import Path

    data = json.loads(template)
    node = next(n for n in data["nodes"] if n[0] == "mixed-singleton")
    node[3] = None
    rejected = set()
    for trial in trials:
        if Fraction(trial["ratio"]) > 1:
            rejected.add(tuple(trial["order"]))
    registered = json.loads(
        (Path(__file__).resolve().parents[1] / "profiles/priority_lemmas.json").read_text()
    )
    if "singleton" not in registered:
        raise ValueError("unregistered rescue")
    for choice in orders((2, 1), ((2, (1,)),)):
        if choice not in rejected and choice == (1, 2):
            node[3] = "min-shared-then-literals"
            return json.dumps(data, sort_keys=True).encode()
    raise ValueError("priority cycle or missing rescue")
