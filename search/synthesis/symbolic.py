"""AND/OR search over a finite partition of arbitrary normalized inputs.

The last bin of each coordinate is an upper ray. A witness is a set of
eligible variables, not a promise that two existential tests use the same
one. Over-approximating the product of those sets can leave open cases.
"""
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import product
from operator import eq, ge, gt, le, lt

from synthesis.language import TINY, fields, require, tests
from .core import Plan, observation, unresolved
from .local import head

OPS = {"<": lt, "<=": le, "=": eq, ">=": ge, ">": gt}


def cap(config, names, minimum):
    return max([minimum] + [v+1 for _, f, _, v in tests(config) if f in names])


def attribute(cell, name):
    p, n, rare, contacts = cell
    return {"degree": p+n, "positive": p, "negative": n, "majority": max(p, n),
            "minority": min(p, n), "rare-length": rare, "binary-contacts": contacts}[name]


def partition(cfg, ceiling):
    binary = cap(cfg, {"binary-contacts"}, 0)
    width = cap(cfg, {"rare-length"}, 3 if binary else 2)
    for p, n in product(range(1, ceiling+1), repeat=2):
        if p+n < 3:
            continue
        for r in range(1, width+1) if min(p, n) == 1 else [0]:
            start = int(r == 2 and binary > 0)
            last = binary if ceiling in (p, n) else min(binary, p+n-int(r > 0 and r != 2))
            for contacts in range(start, last+1):
                yield (p, n, r, contacts)


@dataclass(frozen=True)
class Context:
    allowed: frozenset
    counts: frozenset
    witnesses: tuple = ()
    selected: frozenset = frozenset()
    source: str = ""
    method: str = ""

    def possible(self, name):
        return self.allowed if name == "all" else dict(self.witnesses)[name]

    def names(self):
        return (*[name for name, _ in reversed(self.witnesses)], "all")


def compact(cells):
    return sorted({(max(p, n), min(p, n)) for p, n, _, _ in cells})


def wrap(ctx, child):
    return Plan(child.price, child.size+1, dict(kind="select", source=ctx.source, by=ctx.method,
                                               next=child.node), child.observations)


class Symbolic:
    def __init__(self, budget, local):
        self.budget = budget
        self.local = local
        self.cfg = cfg = budget.config
        self.ceiling = cap(cfg, {"degree", "positive", "negative", "majority", "minority", "m"}, 5)
        self.m_max = cap(cfg, {"m"}, TINY+1)
        self.q = local.q
        self.atoms = tests(cfg)
        self.root = Context(frozenset(partition(cfg, self.ceiling)), frozenset(range(3, self.m_max+1)))
        self.mode = cfg["mode"]
        self.cache = {}

    def constrain(self, context):
        allowed = context.allowed
        if not context.counts:
            return None
        ceiling = max(context.counts)
        if ceiling < self.m_max:
            allowed = frozenset(c for c in allowed if c[0]+c[1] <= ceiling)
        selected = allowed & context.selected
        if context.source:
            if not selected:
                return None
            if context.method == "max-degree" and all(self.ceiling not in c[:2] for c in selected):
                # Maximality applies only within this selector's witness set.
                bound = max(c[0]+c[1] for c in selected)
                allowed -= frozenset(c for c in context.possible(context.source) if c[0]+c[1] > bound)
        domains = tuple((w, possible & allowed) for w, possible in context.witnesses)
        if not allowed or any(not domain for _, domain in domains):
            return None
        return replace(context, allowed=allowed, selected=selected, witnesses=domains)

    def split(self, ctx, atom, label):
        scope, name, op, threshold = atom
        compare = OPS[op]
        if scope == "formula":
            yes = frozenset(m for m in ctx.counts if compare(m, threshold))
            return tuple(self.constrain(replace(ctx, counts=s)) for s in (yes, ctx.counts-yes))
        if scope == "selected":
            require(ctx.source, "test requires a selected centre")
            yes = frozenset(c for c in ctx.selected if compare(attribute(c, name), threshold))
            return tuple(self.constrain(replace(ctx, selected=s)) for s in (yes, ctx.selected-yes))
        yes = frozenset(c for c in ctx.allowed if compare(attribute(c, name), threshold))
        return (self.constrain(replace(ctx, witnesses=ctx.witnesses+((label, yes),))),
                self.constrain(replace(ctx, allowed=ctx.allowed-yes)))

    def selections(self, ctx):
        # The previous selection can still be used. Other witnesses are
        # retained, but do not inherit tests about that selection.
        if ctx.source:
            yield ctx, False
        for source in ctx.names():
            for method in self.cfg["select"]:
                yield replace(ctx, selected=ctx.possible(source), source=source, method=method), True

    def direct(self, ctx):
        if "assign-both" not in self.cfg["actions"]:
            return None
        vectors = {((max(p, n)+int(rare == 1), min(p, n)), int(p+n == 3))
                   for p, n, rare, _ in ctx.selected}
        worst = max((sum(self.q**-d for d in v)*self.local.discount**-k, v) for v, k in vectors)
        return Plan(worst[0], 1, dict(kind="assign-both", binding=ctx.source, drops=list(worst[1])))

    def refine(self, ctx):
        shapes = compact(ctx.selected)
        if len(shapes) != 1 or any(self.ceiling in c[:2] for c in ctx.selected):
            return
        a, b = shapes[0]
        if a+b > 30:
            return
        widths = {r for _, _, r, _ in ctx.selected}
        rare = "unit" if widths == {1} else "nonempty" if min(widths) >= 2 else "any"
        # A known centre still admits emptiness tests and direct products
        # when other variables have unbounded degree. In that case there
        # is no finite table licensing a neighbour exposure.
        bounded = all(self.ceiling not in (p, n) and p+n <= 30 for p, n, *_ in ctx.allowed)
        degrees = sorted({d for p, n, *_ in ctx.allowed for d in ((p, n), (n, p))}) if bounded else []
        order = [1]*a+[-1]*b
        candidate = self.local.solve(head(order, rare), degrees)
        return Plan(candidate.price, candidate.size+1, dict(kind="local", binding=ctx.source,
                    degree=[a, b], rare=rare, neighbours=list(map(list, degrees)), proof=candidate.node),
                    candidate.observations)

    def terminals(self, ctx):
        if "tiny" in self.cfg["terminals"] and max(ctx.counts) <= TINY:
            yield Plan(Fraction(0), 1, dict(kind="terminal", name="tiny", bound=TINY))
        if "matching" in self.cfg["terminals"] and all(
                p+n == 3 and r == 1 for p, n, r, _ in ctx.allowed):
            yield Plan(Fraction(0), 1, dict(kind="terminal", name="matching", lemma="matching-v1"))

    def questions(self, ctx, label):
        possible = []
        for atom in self.atoms:
            selections = self.selections(ctx) if atom[0] == "selected" else [(ctx, False)]
            for current, bind in selections:
                yes, no = self.split(current, atom, label)
                if yes is None or no is None:
                    continue
                # Only a ranking heuristic. Every question keeps both successors.
                group = (yes.possible(label) if atom[0] == "exists-variable" else
                         yes.selected if atom[0] == "selected" else yes.allowed)
                min_degree = min(p+n for p, n, *_ in group)
                majority = min(max(p, n) for p, n, *_ in group)
                affordable = ("assign-both" in self.cfg["actions"] and all(
                    self.q**-p+self.q**-n <= self.local.discount**int(p+n == 3) for p, n in compact(group)))
                # Among immediately dispatchable groups prefer a weaker
                # threshold that discharges more cells in one question.
                score = (not affordable, -len(group) if affordable else 0,
                         -min_degree, -majority, len(compact(group)), bind, atom)
                possible.append((score, current, bind, atom, yes, no))
        return sorted(possible, key=lambda x: x[0])

    def decision(self, ctx, atom, yes, no, left, path, fixed=None):
        label = "w"+str(self.cfg["limits"]["tests"]-left)
        node = dict(kind="test", test=list(atom))
        if atom[0] == "exists-variable":
            node["witness"] = label
        if atom[0] == "selected":
            node["binding"] = ctx.source
        if fixed is not None:
            require({k: v for k, v in fixed.items() if k not in ("yes", "no")} == node,
                    "invalid frozen witness or predicate")
        children = []
        for name, child in (("yes", yes), ("no", no)):
            sub = fixed[name] if fixed is not None else None
            if child is None:
                require(sub in (None, {"kind": "hole"}, {"kind": "local-hole"}, {"kind": "impossible"}),
                        f"unreachable fixed {name} branch under {list(atom)} at {path}")
                plan = Plan(Fraction(0), 1, dict(kind="impossible"))
            else:
                plan = self.visit(child, left-1, path+[(list(atom), name)], sub)
            node[name] = plan.node
            children.append(plan)
        return observation(node, children)

    def fixed(self, ctx, left, path, node):
        if node == {"kind": "local-hole"}:
            require(ctx.source, "local hole requires a selected centre")
            if not self.budget.enter("symbolic-leaf", [path, ctx.source, ctx.method]):
                return unresolved("state-limit", path=path)
            choices = [p for p in (self.direct(ctx), self.refine(ctx)) if p is not None]
            return min(choices, key=Plan.key) if choices else unresolved("no-admissible-action")
        if node["kind"] == "select":
            fields(node, ["kind", "by", "source", "next"])
            require(node["source"] in ctx.names() and node["by"] in self.cfg["select"], "invalid fixed selector")
            current = replace(ctx, source=node["source"], method=node["by"], selected=ctx.possible(node["source"]))
            return wrap(current, self.visit(current, left, path+[["select", current.source, current.method]],
                                            node["next"]))
        if node["kind"] == "test":
            atom = tuple(node["test"])
            require(left and atom in self.atoms, "invalid fixed predicate")
            yes, no = self.split(ctx, atom, "w"+str(self.cfg["limits"]["tests"]-left))
            return self.decision(ctx, atom, yes, no, left, path, node)
        if node["kind"] == "assign-both" and ctx.source:
            plan = self.direct(ctx)
            require(plan and plan.node == node, "invalid fixed assignment")
            return plan
        if node["kind"] == "local" and ctx.source:
            # A frozen sibling is not re-optimized. Its supplied drops are
            # predictions only, checked from scratch on final publication.
            def size(proof):
                return 1+sum(size(e["proof"]) for e in proof.get("alternatives", []))

            def estimate(proof):
                if proof["kind"] == "strategy":
                    return self.local.fixed_price(proof, 1+size(proof["proof"]), node["neighbours"])
                require(proof["kind"] == "inspect", "invalid fixed neighbourhood")
                return observation(proof, [estimate(edge["child"]) for edge in proof["children"]], local=True)

            child = estimate(node["proof"])
            return Plan(child.price, child.size+1, node, child.observations)
        if node["kind"] == "terminal":
            for plan in self.terminals(ctx):
                if node == plan.node:
                    return plan
        raise ValueError("fixed node is not licensed by its context")

    def visit(self, ctx, left, path, fixed=None):
        if fixed is not None and fixed != {"kind": "hole"}:
            return self.fixed(ctx, left, path, fixed)
        key = (ctx, left)
        if key in self.cache:
            self.budget.hits += 1
            return self.cache[key]
        if not self.budget.enter("symbolic", [path, left, ctx.source, ctx.method]):
            return unresolved("state-limit", path=path)
        candidates = []

        def accept(plan):
            if plan is not None:
                candidates.append(plan)
                if not path:
                    self.budget.checkpoint = min(candidates, key=Plan.key)
                return plan.closed and self.mode == "reach"
            return False

        def finish():
            result = min(candidates, key=Plan.key) if candidates else unresolved(
                "no-admissible-action", shapes=compact(ctx.allowed), implication="derive a legal leaf from these exclusions")
            self.cache[key] = result
            self.budget.record(kind="decision", path=path, remaining=left, shapes=compact(ctx.allowed),
                               alternatives=[p.alternative() for p in candidates],
                               chosen=result.alternative(), reason="worst cost, inspections, nodes",
                               **result.summary())
            return result

        for terminal in self.terminals(ctx):
            if accept(terminal):
                return finish()
        selections = list(self.selections(ctx))
        for current, bind in selections:
            plan = self.direct(current)
            if plan and accept(wrap(current, plan) if bind else plan):
                return finish()

        questions = self.questions(ctx, "w"+str(self.cfg["limits"]["tests"]-left)) if left else []
        # Give a question that can immediately license an allowed terminal
        # a chance before expanding a neighbourhood. Without such a question
        # try to stop locally, even if some test budget remains.
        terminal_split = any(next(self.terminals(side), None) is not None
                             for _, _, _, _, yes, no in questions for side in (yes, no))
        for postpone in (False, True):
            for current, bind in selections:
                if terminal_split != postpone:
                    continue
                plan = self.refine(current)
                if plan and accept(wrap(current, plan) if bind else plan):
                    return finish()
            if postpone:
                break
            for _, current, bind, atom, yes, no in questions:
                trail = path+([["select", current.source, current.method]] if bind else [])
                plan = self.decision(current, atom, yes, no, left, trail)
                if accept(wrap(current, plan) if bind else plan) or self.budget.pending:
                    return finish()
        return finish()

    def run(self):
        return self.visit(self.root, self.cfg["limits"]["tests"], [], self.cfg.get("fixed"))
