"""Run a verified strategy, checking its actual mass at every recursive call."""

import sys
from collections import Counter

from . import weighted
from .core import INF, integer, rational, require
from .library import bindings, profile, unpack
from .measure import delta, rank, ratio


class Solver:
    def __init__(self, policy, *, library=(), audit=False, trace=None):
        from verifier.vcsp.bounds import replay_weighted

        self.policy = policy
        self.profile = policy["profile"]
        self.audit, self.trace = audit, trace
        if self.profile == "weighted":
            self.report = replay_weighted(policy)
        else:
            from verifier.vcsp.other import replay

            self.report = replay(policy)
            if "residual" in policy:
                self.residual = Solver(policy["residual"], audit=audit)
        self.point = {k: rational(x) for k, x in policy["point"].items()}
        unit = next(iter(set(self.point) - {"m", "degree3", "degree4"}), "unit")
        self.axes = ["m", "degree3", unit]
        if "degree4" in self.point:
            self.axes.append("degree4")
        self.library = []
        for document in library:
            for item in unpack(document):
                require(profile(item) == self.profile, "library profile mismatch")
                self.library.append(item)
        self.stats = Counter()

    def _domain(self, f):
        require(f.profile == self.profile, "unexpected profile")
        for c in f.factors:
            if self.profile == "minones":
                require(c.op == "or" and c.cost == INF and len(c.args) <= 3, "invalid Min-Ones input")
            else:
                require(
                    c.op in (("or",) if self.profile == "weighted" else ("or", "and"))
                    and c.cost != INF
                    and c.cost.denominator == 1,
                    "invalid gate input",
                )
        if self.profile == "signed":
            from .other import accepts

            require(accepts(f, self.policy["ratio"]), "signed reward ratio outside policy")

    def solve(self, f, k=None, *, prefix=None):
        require(f.offset == 0, "expected a native input")
        self._domain(f)
        self.stats.clear()
        if hasattr(self, "residual"):
            self.residual.stats.clear()
        budget = k
        if self.profile == "minones":
            k = len(f.variables) if k is None else integer(k)
        else:
            require(k is None, "only Min-Ones uses k")
        sys.setrecursionlimit(max(sys.getrecursionlimit(), 1000 + 12 * (len(f.variables) + len(f.factors))))
        if prefix is not None:
            from .library import execute_prefix

            def finish(state):
                self._domain(state)
                self.stats["prefix-leaves"] += 1
                if state.offset == INF:
                    return INF, None
                return self._solve(state, k)

            value, ones = execute_prefix(prefix, f, finish)
        else:
            value, ones = self._solve(f, k)
        if hasattr(self, "residual"):
            self.stats["weighted-calls"] = self.residual.stats["calls"]
        if ones is None:
            require(self.profile == "minones" and value == INF, "missing witness")
            return None
        require(f.value(ones) == value, "wrong lifted objective")
        return f.answer(ones, budget)

    def _solve(self, f, k):
        if self.profile == "weighted":
            root, frames = weighted.clean(f, audit=self.audit)
            value, ones = self._weighted(root)
            if ones is not None:
                ones = weighted.undo(frames, ones)
        else:
            from .other import solve

            value, ones = solve(self, f, k)
        return value, ones

    def bindings(self, f):
        for item, _, calls in bindings(self.library, f):
            # A user-supplied rule can copy a tail. Along a path with
            # strictly decreasing rank, only a decrease in the number
            # of slots can increase total width. Bound each increase
            # by the statically specified heads of this finite program.
            # A projection carries at most two nonduplicated tails and
            # emits at most five heads of at most two literals each.
            maximum = rank(f)[1] + (
                10
                if "window" in item
                else sum(len(body) for action in item["rule"]["actions"] for _, body, _ in action["emit"])
            )
            if any(rank(g)[1] > maximum for g, _ in calls):
                continue
            yield "library-" + item["id"], calls, None

    def _plan(self, f, plan):
        kind, calls, record = plan
        children = []
        prices = []
        for i, (g, recover) in enumerate(calls):
            child, frames = weighted.clean(g, audit=self.audit)
            effect = delta(f, child, self.point)
            cost = ratio(effect, self.point)
            if record:
                upper = ratio(dict(zip(self.axes, record["worst"][i], strict=True)), self.point)
                require(cost <= upper, f"effect exceeds certificate {record['star']}, {effect}")
            children.append((child, frames, recover))
            prices.append(cost)
        return sum(prices), kind, children, record

    def _weighted(self, f):
        self.stats["calls"] += 1
        if not f.factors:
            return f.offset, set()
        plan = weighted.select(
            f, self.policy["tree"], self.policy["pairs"], self.policy["projection"], audit=self.audit
        )
        if plan[0] == "terminal":
            self.stats["terminal"] += 1
            if "pairs" in self.policy["tree"]:
                from .edge import close

                return close(f, self.policy["tree"]["pairs"], self.stats, self.audit)
            return weighted.bounded_terminal(f, audit=self.audit)
        best = self._plan(f, plan)
        require(best[0] <= 1, "policy exceeded total mass")
        for candidate in self.bindings(f):
            alt = self._plan(f, candidate)
            if alt[0] < best[0]:
                best = alt
        price, kind, children, record = best
        if record and "focus" in record:
            self.stats["inspections"] += 1
            self.stats["recentered"] += record["focus"]
        if record and "result" in record:
            self.stats["probe-" + record["result"]] += 1
        if self.trace is not None:
            self.trace.append(
                dict(
                    action=kind,
                    star=record and record["star"],
                    observation=record and record.get("result"),
                    ratio=str(price),
                    changes=[delta(f, g, self.point) for g, _, _ in children],
                )
            )
        self.stats[kind] += 1
        answer = INF, None
        for g, frames, recover in children:
            require(rank(g) < rank(f), "nondecreasing recursion")
            value, xs = self._weighted(g)
            if value < answer[0]:
                assignment = recover(weighted.undo(frames, xs))
                if self.audit:
                    # Restricting private values can overpay in a
                    # nonoptimal arm. Restoration minimizes the block
                    # again, and equality is required at the minimum.
                    require(f.value(assignment) <= value, "bad step witness")
                answer = value, assignment
        if self.audit:
            require(f.value(answer[1]) == answer[0], "no tight branch")
        return answer
