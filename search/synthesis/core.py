"""Common comparison and resource accounting for bounded strategy searches."""
from dataclasses import dataclass
from fractions import Fraction

from synthesis.language import digest, encode

DEFAULT_INCIDENCES = 250000


@dataclass(frozen=True)
class Plan:
    price: Fraction | None
    size: int
    node: dict
    observations: int = 0

    @property
    def closed(self):
        return self.price is not None and self.price <= 1

    def key(self):
        return self.price is None, self.price, self.observations, self.size

    def summary(self):
        return dict(cost=str(self.price) if self.price is not None else None,
                    size=self.size, observations=self.observations, closed=self.closed)

    def alternative(self):
        """Identify the choice made here without copying a whole subtree."""
        node = self.node
        info = self.summary()
        if node["kind"] == "select":
            info.update(source=node["source"], by=node["by"])
            node = node["next"]
        for field in ("kind", "test", "binding", "op", "site", "name", "groups", "degree", "drops", "reason"):
            if field in node:
                info[field] = node[field]
        if "children" in node:
            info["outcomes"] = len(node["children"])
        return info


def unresolved(reason, **details):
    return Plan(None, 1, dict(kind="open", reason=reason, details=details))


def observation(node, children, *, local=False):
    """An observation takes a maximum. Recursive sums live in action semantics."""
    price = None if any(c.price is None for c in children) else max(c.price for c in children)
    return Plan(price, 1+sum(c.size for c in children), node,
                int(local)+sum(c.observations for c in children))


class Budget:
    def __init__(self, config, completed=(), *, compact_history=False):
        self.config = config
        self.limit = config["limits"]["states"]
        self.incidence_limit = DEFAULT_INCIDENCES
        self.history = []
        self.compact_history = compact_history
        self.pending = {}
        self.visited = set(completed)
        self.initial = len(self.visited)
        self.hits = 0
        self.checkpoint = None

    def enter(self, kind, key):
        identity = digest([kind, key])
        if identity in self.visited:
            return True
        if len(self.visited) - self.initial >= self.limit:
            self.pending[identity] = dict(kind=kind, state=key)
            return False
        self.visited.add(identity)
        return True

    def defer(self, kind, **state):
        self.pending[digest([kind, state])] = dict(kind=kind, state=state)

    def record(self, **row):
        # A long finite run can have tens of thousands of alternatives.
        # CLI runs only need the JSON snapshot. Keep structured rows for
        # programmatic callers without retaining their object graph here.
        self.history.append(encode(row) if self.compact_history else row)

    @property
    def stats(self):
        return dict(states=len(self.visited), resumed=self.initial, hits=self.hits,
                    queued=len(self.pending))


def frontier(plans, *, local=False):
    """Retain a cheaper large subtree AND a smaller expensive one.

    A sibling can mask the cost difference under max. Keeping only one
    lexicographic optimum per child would get the tree-size tie break wrong.
    """
    def size(p):
        return (p.observations, p.size) if local else p.size

    plans = sorted(plans, key=lambda p: (p.price is None, p.price, size(p)))
    result = []
    for p in plans:
        if p.price is None and result:
            continue
        if not result or size(p) < size(result[-1]):
            result.append(p)
    return result


def combine(choices, build, *, local=False):
    """Exact Pareto composition under (max price, additive size)."""
    if any(not opts for opts in choices):
        return []
    if any(opts[0].price is None for opts in choices):
        return [build([opts[-1] for opts in choices])]
    # Each input frontier is already sorted by price and strictly decreasing
    # size. A new combination becomes possible only at one of its prices.
    feasible = max(opts[0].price for opts in choices)
    thresholds = sorted({feasible} | {p.price for opts in choices for p in opts[1:] if p.price > feasible})
    return frontier((build([next(p for p in reversed(opts) if p.price <= t)
                            for opts in choices]) for t in thresholds), local=local)
