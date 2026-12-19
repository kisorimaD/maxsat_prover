"""Minimax over observable refinements, using the C++ residual engine at each node."""
from dataclasses import replace
from math import comb
from fractions import Fraction
import json
import subprocess

from synthesis.language import ACTIONS, ROOT, require
from . import triples
from .core import Plan, combine, frontier, observation, unresolved


def head(order, rare="any"):
    return tuple((1 if s == 1 else {"any": 1, "unit": 0, "nonempty": 2}[rare], s)
                 for s in order)


def decorate(node):
    """Persist both the row mask and the explicit signed quotient for replay."""
    size = 1
    for edge in node.get("alternatives", []):
        if node["kind"] == "cover":
            rows = edge["rows"]
            edge["mask"] = sum(1 << r for r in rows)
            columns = {}
            images = []
            for j, v in enumerate(node["variables"]):
                col = sum(((row >> j) & 1) << i for i, row in enumerate(rows))
                inverse = ((1 << len(rows)) - 1) ^ col
                if not col or not inverse:
                    images.append(bool(col))
                elif inverse in columns:
                    images.append(-columns[inverse])
                else:
                    images.append(columns.setdefault(col, v))
            edge["images"] = images
        size += decorate(edge["proof"])
    return size


class Worker:
    def __enter__(self):
        self.child = subprocess.Popen([ROOT / "obj/local-worker"], text=True,
                                      stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        return self

    def __exit__(self, *exc):
        if exc[0]:
            self.child.kill()
        self.child.__exit__(*exc)
        status = self.child.returncode
        if not exc[0] and status:
            raise RuntimeError(f"local worker exited {status}")

    def ask(self, state, *args):
        words = [*args, len(state)]
        for row in state:
            words.extend((*row, 0))
        print(*words, file=self.child.stdin, flush=True)
        line = self.child.stdout.readline()
        if not line:
            if self.child.wait() == 3:
                raise MemoryError("local worker exceeded its address-space limit")
            raise RuntimeError("no response from local worker")
        return json.loads(line)


class LocalSearch:
    def __init__(self, budget, worker):
        self.budget = budget
        self.config = cfg = budget.config
        self.discount = Fraction(cfg["domain"].get("discount", 1))
        self.target = Fraction(cfg["target"])
        self.q = self.target*self.discount
        self.impacts = {}
        self.flags = sum(1 << ACTIONS.index(a) for a in cfg["actions"])
        self.worker = worker
        self.searched = {}
        self.cache = {}
        self.continuations = {}
        self.root = None

    def direct(self, state):
        if state not in self.searched:
            op = "price" if self.discount == 1 else "search"
            reply = self.worker.ask(state, op, self.q, self.config["limits"]["branch_depth"], self.flags)
            if reply:
                if op == "search":
                    self.impacts[state] = triples.summarize(reply["proof"], reply["drops"])
                    reply["size"] = decorate(reply["proof"])
                cost = sum(self.q ** -d for d in reply["drops"])
                plan = Plan(cost, 1+reply["size"], dict(kind="estimate", state=state))
            else:
                plan = unresolved("no-admissible-action", row=0, head=state)
            self.searched[state] = plan
        return self.searched[state]

    def fixed_price(self, proof, size, degrees):
        if self.discount == 1:
            cost = sum(self.q**-d for d in proof["drops"])
        else:
            effects = triples.summarize(proof["proof"], proof["drops"])
            cost = triples.price(self.target, self.discount, effects, degrees)
        return Plan(cost, size, proof)

    def materialize(self, plan):
        """Keep only prices of rejected candidates. Re-run the chosen proofs."""
        def expand(node):
            kind = node["kind"]
            if kind == "estimate":
                state = node["state"]
                expected = self.direct(state)
                reply = self.worker.ask(state, "search", self.q, self.config["limits"]["branch_depth"],
                                        self.flags)
                require(sum(self.q**-d for d in reply["drops"]) == expected.price and
                        1+decorate(reply["proof"]) == expected.size, "unstable local replay")
                return dict(kind="strategy", **reply)
            if kind == "inspect":
                return dict(node, children=[dict(e, child=expand(e["child"])) for e in node["children"]])
            if kind == "select":
                return dict(node, next=expand(node["next"]))
            if kind == "test":
                return dict(node, yes=expand(node["yes"]), no=expand(node["no"]))
            if kind == "local":
                return dict(node, proof=expand(node["proof"]))
            return node

        return replace(plan, node=expand(plan.node))

    def refinements(self, state, degrees):
        if "empty-tail" in self.config["inspect"]:
            for i, (shape, *lits) in enumerate(state):
                if shape == 1:
                    yield ("empty-tail", i+1, 2, [(label, state[:i]+((s, *lits),)+state[i+1:])
                                               for s, label in ((0, "empty"), (2, "nonempty"))])
        if "expose-neighbour" not in self.config["inspect"] or not degrees:
            return
        variables = {abs(x) for _, *lits in state for x in lits}
        sites = [i+1 for i, (s, *_) in enumerate(state) if s]
        if len(variables) >= self.config["limits"]["variables"]:
            self.budget.record(kind="blocked", reason="variable-limit", state=state, open_tails=sites)
            return
        # All choices for one site lead to distinct signed snapshots. Avoid
        # constructing an exponential list just to report an exhausted limit.
        free = len(sites)-1
        total = sum(comb(free, i)*comb(free-i, j)
                    for p, n in degrees for i in range(min(p-1, free)+1)
                    for j in range(min(n, free-i)+1))
        for site in sites:
            count = total+int(state[site-1][0] == 1)
            limit = self.budget.initial+self.budget.limit
            if count > limit:
                self.budget.defer("exposure", state=state, degrees=degrees, site=site, required=count)
                if len(self.budget.visited) >= limit:
                    continue
            # A prefix can advance a small resumed budget. No site with a
            # missing suffix may be considered for the resulting proof.
            take = min(limit, count)
            cases = self.worker.ask(state, "expose", site, take, len(degrees),
                                    *(v for pair in degrees for v in pair))
            require(take == len(cases), "incomplete enumeration of incident clauses")
            yield "expose-neighbour", site, count, [(c, tuple(map(tuple, child))) for c, child in cases]

    def solve(self, state, degrees):
        choices = self.options(state, tuple(sorted(map(tuple, degrees))), self.config["limits"]["inspections"])
        return choices[0]

    def continuation(self, key, plan):
        """A search hint, separate from the certified price frontier.

        A small price improvement can leave many expensive leaves. Count
        such leaves by the number of already named variables, starting
        with the least informative. Retain the most promising partial
        refinement even when it loses on price at the current depth.
        """
        if plan.closed:
            return (0, 0, 0, 0), plan
        if key in self.continuations:
            return self.continuations[key]
        variables = {abs(x) for _, *lits in key[0] for x in lits}
        return tuple(int(i == len(variables)) for i in range(1, 5)), plan

    def extend(self, node, degrees, left):
        """In reach mode, first try to repair the previous depth's expensive leaves."""
        if node["kind"] == "estimate":
            return self.options(node["state"], degrees, left)[0]
        if node["kind"] != "inspect" or not left:
            return None
        sons = []
        for edge in node["children"]:
            choice = self.extend(edge["child"], degrees, left-1)
            if choice is None:
                return None
            sons.append(choice)
        expanded = dict(node, children=[dict(e, child=p.node) for e, p in zip(node["children"], sons)])
        return observation(expanded, sons, local=True)

    def options(self, state, degrees, left):
        # The cache belongs to one target, action catalogue and depth budget.
        # The signed domain carries every path exclusion used by this engine.
        key = (state, degrees, left)
        if key in self.cache:
            self.budget.hits += 1
            return self.cache[key]
        if not self.budget.enter("local", key):
            return [unresolved("state-limit", state=state)]
        direct = self.direct(state)
        if self.discount != 1 and direct.price is not None:
            cost = triples.price(self.target, self.discount, self.impacts[state], degrees)
            direct = replace(direct, price=cost)
        if key == self.root:
            self.budget.checkpoint = direct
        plans = [direct]
        reach = self.config["mode"] == "reach"
        deepen = reach and self.config["limits"]["inspections"] >= 3
        trials = [dict(action="stop", **direct.summary())]
        if left and not (reach and direct.closed):
            # Iterative deepening compares one-step explanations before
            # spending a second observation in a descendant.
            for level in (range(1, left+1) if reach else [left]):
                if reach and level >= 3:
                    counts, prior = self.continuation(key, min(plans, key=Plan.key))
                    if prior.node["kind"] == "inspect":
                        repaired = self.extend(prior.node, degrees, level)
                        if repaired:
                            plans.append(repaired)
                            trials.append(dict(action="extend", depth=level, expensive_by_variables=counts,
                                               clause=prior.node["clause"],
                                               **repaired.summary()))
                            if key == self.root:
                                self.budget.checkpoint = min(plans, key=Plan.key)
                            if repaired.closed or self.budget.pending:
                                break
                for op, site, count, outcomes in self.refinements(state, degrees):
                    if len(outcomes) < count:
                        for _, child in outcomes:
                            self.options(child, degrees, level-1)
                            if len(self.budget.visited) >= self.budget.initial+self.budget.limit:
                                break
                        trials.append(dict(action=op, clause=site, depth=level, outcomes=count,
                                           reason="state-limit", prefix=len(outcomes)))
                        continue
                    children = [self.options(child, degrees, level-1) for _, child in outcomes]

                    def build(sons):
                        node = dict(kind="inspect", op=op, clause=site, children=[
                            dict(choice=choice, child=plan.node)
                            for (choice, _), plan in zip(outcomes, sons)])
                        if op == "expose-neighbour":
                            # All occurrences of a closed variable have already
                            # been placed. The new name orients a signed literal.
                            node["closed"] = sorted({abs(x) for _, *lits in state for x in lits})
                            node["fresh"] = max(node["closed"])+1
                        return observation(node, sons, local=True)

                    options = combine(children, build, local=True)
                    plans.extend(options)
                    if deepen and not self.budget.pending and level < self.config["limits"]["inspections"]:
                        hints = [self.continuation((child, degrees, level-1), opts[0])
                                 for (_, child), opts in zip(outcomes, children)]
                        counts = tuple(map(sum, zip(*(c for c, _ in hints))))
                        prior_counts, prior = self.continuation(key, direct)
                        if counts <= prior_counts:
                            candidate = build([p for _, p in hints])
                            if (counts, candidate.key()) < (prior_counts, prior.key()):
                                self.continuations[key] = counts, candidate
                    if key == self.root:
                        self.budget.checkpoint = min(plans, key=Plan.key)
                    trials.append(dict(action=op, clause=site, depth=level, outcomes=len(children),
                                       **options[0].summary()))
                if (reach and any(p.closed for p in plans)) or self.budget.pending:
                    break
        result = frontier(plans, local=True)
        best = result[0]
        if best.closed:
            self.continuations.pop(key, None)
        if len(trials) > 1 or not best.closed:
            self.budget.record(kind="local", state=state, degrees=degrees, inspections=left,
                               trials=trials, chosen=best.node.get("op", "stop"),
                               site=best.node.get("clause"), reason="worst cost, inspections, nodes",
                               **best.summary())
        self.cache[key] = result
        return result

    def template(self):
        d = self.config["domain"]
        state = head(d["order"], d["rare"])
        self.root = (state, tuple(map(tuple, d["neighbours"])), self.config["limits"]["inspections"])
        return self.solve(state, d["neighbours"])
