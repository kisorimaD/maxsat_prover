"""Finite AND/OR synthesis. Global sets are bitsets of observation signatures."""
from collections import Counter, defaultdict
from contextlib import contextmanager
from fractions import Fraction
from itertools import product
from math import comb
import subprocess

from synthesis.language import ROOT, encode, fields, require, tests
from .core import Plan, combine, frontier, observation, unresolved
from .symbolic import OPS


def universe(n, width):
    for word in range(1, 3**n):
        row = tuple(v if d == 1 else -v for v in range(1, n+1)
                    if (d := word // 3**(v-1) % 3))
        if len(row) <= width:
            yield row


def decode(v):
    return v & 7, v >> 3 & 7, v >> 6 & 7, v >> 9 & 7, v >> 12 & 3, v >> 14


def describe(rows, n):
    # Keep the last width for each sign. Only a sign with one occurrence
    # can contribute this width to a predicate on a normalized formula.
    counts = [[0]*7 for _ in range(n)]
    for row in rows:
        width = len(row)
        for lit in row:
            cell, negative = counts[abs(lit)-1], lit < 0
            cell[negative] += 1
            cell[2+negative] += width == 1
            cell[4+negative] = width
            cell[6] += width == 2
    return tuple((p, m, up, um, wp if p == 1 else wm if m == 1 else 0, binary)
                 for p, m, up, um, wp, wm, binary in counts)


def member_mask(indices):
    result = bytearray()
    for i in indices:
        if i//8 >= len(result):
            result.extend(bytes(i//8+1-len(result)))
        result[i//8] |= 1 << (i % 8)
    return int.from_bytes(result, "little")


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


@contextmanager
def worker():
    with subprocess.Popen([ROOT/"obj/finite-worker"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True) as proc:
        try:
            yield proc
            status = proc.wait()
            if status == 3:
                raise MemoryError("finite worker exceeded its address-space limit")
            if status:
                raise RuntimeError("finite worker failed")
        except BaseException:
            # The quotient can take time to compute before the first byte
            # appears on stdout. Respect an interruption during that interval.
            proc.kill()
            raise


def bench(cfg, raw=False):
    d = cfg["domain"]
    names = {name for _, name, _, _ in tests(cfg)}
    flags = (int(bool(names & {"positive", "negative"})) + 2*("rare-length" in names)
             + 4*("binary-contacts" in names) + 8*raw)
    counts, removal, incidence = Counter(), {}, defaultdict(list)
    for n, m in product(d["variables"], d["clauses"]):
        clauses = list(universe(n, d["width"]))
        with worker() as proc:
            print(n, m, d["width"], len(d["weights"]), int(d["repeats"]), flags, file=proc.stdin)
            proc.stdin.close()
            for line in proc.stdout:
                code, *numbers = line.split()
                first, *data = map(int, numbers)
                if code == "end":
                    removal[f"{n}/{m}"] = dict(zip(("unused", "pure", "resolve11", "kept"), [first, *data]))
                    continue
                if code == "s":
                    signature = tuple(map(decode, data))
                else:
                    rows = tuple(clauses[i] for i in data)
                    signature = describe(rows, n)
                if "signature" in d and sorted([max(p, n), min(p, n)] for p, n, *_ in signature) != d["signature"]:
                    continue
                if code == "f":
                    incidence[m, signature].append(rows)
                counts[m, signature] += first
    require(counts, "the requested bench contains no normalized inputs")
    return counts, removal, incidence


def fixed_observation(node):
    if not node:
        return False
    return node["kind"] == "observe" or any(fixed_observation(node.get(k)) for k in ("next", "yes", "no"))


def incidence_budget(budget):
    """Count structures before retaining incidence for local observations.

    At k=1 all available products are the ordinary binary split. A test of
    emptiness alone cannot improve its price or its size. Without an exposure
    the assignment quotient is therefore exact.
    """
    cfg = budget.config
    domain = cfg["domain"]
    needed = ("expose-neighbour" in cfg["inspect"] and cfg["limits"]["variables"] >= 2
              or fixed_observation(cfg.get("fixed")))
    if not needed or not cfg["limits"]["inspections"]:
        return False, None
    upper = 0
    for n in domain["variables"]:
        count = sum(1 for _ in universe(n, domain["width"]))
        for m in domain["clauses"]:
            upper += comb(count+m-1 if domain["repeats"] else count, m)
    if upper > budget.incidence_limit:
        # Multiplicity of the weights cannot affect the incidence count.
        subset = dict(cfg, predicates=[], domain=dict(domain, weights=[1]))
        counts, _, _ = bench(subset)
        total = sum(counts.values())
        if total > budget.incidence_limit:
            return False, dict(required=total, limit=budget.incidence_limit)
    return True, None


def matches(item, atom):
    p, n, _, _, rare, binary = item
    x = {"degree": p+n, "positive": p, "negative": n, "majority": max(p, n),
         "minority": min(p, n), "rare-length": rare, "binary-contacts": binary}[atom[1]]
    return OPS[atom[2]](x, atom[3])


def index_of(signature, atom, by):
    domain = [i for i, item in enumerate(signature) if atom is None or matches(item, atom)]
    if not domain:
        return None
    if by == "first":
        return domain[0]
    return max(domain, key=lambda i: sum(signature[i][:2]))


def select(plan, selection):
    return Plan(plan.price, 1+plan.size, dict(kind="select", source=selection[0], by=selection[1],
                                             next=plan.node), plan.observations)


class Finite:
    def __init__(self, budget):
        self.budget = budget
        self.cfg = cfg = budget.config
        self.atoms = tests(cfg)
        raw, self.blocked = incidence_budget(budget)
        self.counts, self.removal, self.incidence = bench(cfg, raw)
        self.entries = list(self.counts)
        self.full = (1 << len(self.entries))-1
        self.q = Fraction(cfg["target"])
        self.cache = {}
        self.reach = cfg["mode"] == "reach"
        self.masks, self.prices = {}, {}
        self.inspect = None
        if self.incidence:
            from .finite_local import Local
            self.inspect = Local(budget)

    @staticmethod
    def resolve(binding, witnesses):
        if not binding:
            return None
        source, by = binding
        return dict(witnesses).get(source), by

    def answers(self, atom, selected):
        if atom[0] != "selected":
            selected = None
        key = (atom, selected)
        if key not in self.masks:
            def positive(m, signature):
                if atom[0] == "formula":
                    return OPS[atom[2]](m, atom[3])
                if atom[0] == "exists-variable":
                    return any(matches(c, atom) for c in signature)
                pos = index_of(signature, *selected)
                return pos is not None and matches(signature[pos], atom)
            self.masks[key] = member_mask(i for i, x in enumerate(self.entries) if positive(*x))
        return self.masks[key]

    def leaves(self, mask, witnesses, binding, fixed=None):
        origin = self.resolve(binding, witnesses)
        plans = []
        if (not fixed or fixed["kind"] == "products") and (
                "assign-both" in self.cfg["actions"] or "group-cover" in self.cfg["actions"]):
            if origin not in self.prices:
                groups = defaultdict(list)
                for i, (_, signature) in enumerate(self.entries):
                    x = index_of(signature, *origin)
                    if x is not None:
                        p, n, up, un, _, _ = signature[x]
                        groups[tuple(sorted((p+un, n+up)))].append(i)
                self.prices[origin] = sorted(
                    [(sum(self.q**-d for d in pair), member_mask(ids)) for pair, ids in groups.items()],
                    reverse=True)
            worst = next(p for p, ids in self.prices[origin] if ids & mask)
            if fixed:
                # The only legal products before an exposure are the two
                # singleton rows. Replay validates the binding, action and masks.
                return [Plan(worst, 3, fixed)]
            op = "assign-both" if "assign-both" in self.cfg["actions"] else "group-cover"
            plans.append(Plan(worst, 3, dict(kind="products", op=op, binding=binding[0], groups=[[0], [1]])))
            if self.reach and worst <= 1:
                return plans
        if self.inspect:
            frames = []
            for i in members(mask):
                entry = self.entries[i]
                pos = index_of(entry[1], *origin)
                p, n, *_ = entry[1][pos]
                x = (pos+1) if p >= n else -(pos+1)
                frames.extend((rows, (x,)) for rows in self.incidence[entry])
            left = self.cfg["limits"]["inspections"]
            if fixed:
                return [self.inspect.frozen(frames, fixed, left)]
            plans.extend(self.inspect.solve(tuple(frames), binding[0], left))
        require(not fixed, "invalid fixed action")
        return frontier(plans)

    def visit(self, mask, witnesses, binding, left, path, fixed=None):
        if not mask:
            require(fixed in (None, {"kind": "hole"}, {"kind": "local-hole"}, {"kind": "impossible"}),
                    f"unreachable fixed branch at {path}")
            return [Plan(Fraction(0), 1, dict(kind="impossible"))]
        if fixed == {"kind": "hole"}:
            fixed = None
        if fixed == {"kind": "local-hole"}:
            require(binding, "a local hole requires a selected centre")
            if not self.budget.enter("finite-leaf", [path, binding]):
                return [unresolved("state-limit", path=path)]
            return self.leaves(mask, witnesses, binding) or [unresolved("no-admissible-action", row=0)]
        # The cache is scoped to one grammar, coefficient point and bench.
        # mask encodes all path exclusions, including selected-only answers.
        key = (mask, witnesses, binding, left, encode(fixed))
        if key in self.cache:
            self.budget.hits += 1
            return self.cache[key]
        if not fixed and not self.budget.enter("finite", [path, left]):
            return [unresolved("state-limit", path=path)]
        names = ["all"]+[w for w, _ in witnesses]
        selectors = list(product(names, self.cfg["select"]))
        changes = [pair for pair in selectors if pair != binding]
        answer = []

        def consider(plan):
            answer.append(plan)
            if not path:
                winner = frontier(answer)[0]
                self.budget.checkpoint = Plan(winner.price, winner.size,
                    dict(kind="bench", normalization=self.removal, tree=winner.node))

        def done():
            if not answer:
                example = next(members(mask))
                answer.append(unresolved("no-admissible-action", row=0, signature=self.entries[example]))
            result = frontier(answer)
            self.cache[key] = result
            self.budget.record(kind="finite", path=path, signatures=mask.bit_count(), left=left,
                               compared=len(answer), alternatives=[p.alternative() for p in answer],
                               reason="worst cost, nodes", frontier=[p.alternative() for p in result])
            return result

        if fixed and fixed["kind"] == "select":
            fields(fixed, ["kind", "source", "by", "next"])
            pair = fixed["source"], fixed["by"]
            require(pair in selectors, "invalid fixed selector")
            return [select(p, pair) for p in self.visit(mask, witnesses, pair, left,
                                                       path+[["select", *pair]], fixed["next"])]
        if fixed and fixed["kind"] != "test":
            require(binding, "a frozen action requires a selected centre")
            return self.leaves(mask, witnesses, binding, fixed)
        if not fixed:
            for pair in ([binding] if binding else [])+changes:
                for p in self.leaves(mask, witnesses, pair):
                    consider(select(p, pair) if binding != pair else p)
                    if self.reach and p.closed:
                        return done()
        if left:
            label = f'w{self.cfg["limits"]["tests"]-left}'
            for atom in self.atoms:
                if fixed and list(atom) != fixed["test"]:
                    continue
                # Even a formula-wide question may profit from a shared
                # selector before the split. Charging it in both subtrees
                # instead would give the wrong minimum size at equal cost.
                options = [binding] if fixed else [binding, *changes]
                for selected in options:
                    if atom[0] == "selected" and selected is None:
                        continue
                    yes = mask & self.answers(atom, self.resolve(selected, witnesses))
                    no = mask ^ yes
                    acquire = atom[0] == "exists-variable"
                    if not fixed and (not yes or (not no and (not acquire or atom in dict(witnesses).values()))):
                        continue
                    node = dict(kind="test", test=list(atom))
                    if acquire:
                        node["witness"] = label
                    if atom[0] == "selected":
                        node["binding"] = selected[0]
                    if fixed:
                        require({k: v for k, v in fixed.items() if k not in ("yes", "no")} == node,
                                "wrong fixed witness")
                    prefix = path+([["select", *selected]] if selected != binding else [])
                    choices = [
                        self.visit(group, witnesses+(((label, atom),) if acquire and name == "yes" else ()),
                                   selected, left-1, prefix+[[list(atom), name]], fixed[name] if fixed else None)
                        for group, name in ((yes, "yes"), (no, "no"))]
                    for p in combine(choices, lambda sons: observation(
                            dict(node, yes=sons[0].node, no=sons[1].node), sons)):
                        consider(select(p, selected) if selected != binding else p)
                        if self.reach and p.closed or self.budget.pending:
                            return done()
        require(fixed is None or answer, "unknown frozen question")
        return done()

    def run(self):
        if self.blocked and fixed_observation(self.cfg.get("fixed")):
            self.budget.defer("finite-incidence", **self.blocked)
            return unresolved("incidence-limit", **self.blocked)
        options = self.visit(self.full, (), None, self.cfg["limits"]["tests"], [], self.cfg.get("fixed"))
        best = options[0]
        if self.blocked:
            self.budget.record(kind="incidence-limit", retained="assignment quotient", **self.blocked)
            self.budget.defer("finite-incidence", **self.blocked)
        if self.budget.pending:
            self.budget.optimization = "interrupted"
        elif not self.reach:
            self.budget.optimization = ("optimal-on-declared-bench" if best.price is not None
                                        else "exhausted-no-admissible-action")
        else:
            self.budget.optimization = "reachability"
        return Plan(best.price, best.size, dict(kind="bench", normalization=self.removal, tree=best.node))


def synthesize(budget):
    return Finite(budget).run()
