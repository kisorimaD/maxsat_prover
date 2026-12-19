"""Min-Ones plug-in. Observations establish fresh endpoints for local marks."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

from search.coupled_model import HEADS, MU, universe
from .core import Plan, combine, frontier, observation, unresolved


def direct(cfg, alias, available):
    beta = 1/Fraction(cfg["target"])
    # The four disjunctions of strong witnesses are independent bits here.
    # The checker instead enumerates both endpoints of every pair.
    rows = [r for r in universe() if not alias or (r >> 6 & 1) == (r >> (alias-1) & 1)]
    hard = [r for r in rows if not any(t != r and t & r == t for t in rows)]
    options = {}
    if "pin" in cfg["actions"]:
        for size in range(1, cfg["limits"]["pins"]+1):
            for pins in combinations(range(1, 8), size):
                if 7 in pins and alias != 0 and set(pins)-{1, 4, 7}:
                    continue
                need = sum(1 << (x-1) for x in pins)
                for j in range(-1, 4 if "mark" in cfg["actions"] else 0):
                    if j >= 0:
                        compatible = {1, 4, HEADS[j]} | {p for pair, p in available if pair == j}
                        if set(pins)-compatible:
                            continue
                    mask = need if j == -1 else need | (1 << (7+j))
                    hit = sum(1 << i for i, row in enumerate(hard) if row & mask == mask)
                    if hit:
                        option = (beta**size * (1 if j == -1 else MU), pins,
                                  () if j == -1 else ((8+2*j, 9+2*j),))
                        options[hit] = min(option, options.get(hit, option))
    by_row = [[s for s in options if s & (1 << j)] for j in range(len(hard))]
    if not all(by_row):
        return unresolved("uncovered-row", row=hard[by_row.index([])], alias=alias)
    order = sorted(range(len(hard)), key=lambda j: len(by_row[j]))

    @lru_cache(None)
    def cover(mask):
        if not mask:
            return Fraction(0), ()
        i = next(j for j in order if mask & (1 << j))
        best = None
        for s in by_row[i]:
            price, pins, pairs = options[s]
            value, suffix = cover(mask & ~s)
            trial = value+price, ((pins, pairs),)+suffix
            if best is None or (trial[0], len(trial[1])) < (best[0], len(best[1])):
                best = trial
        return best
    price, actions = cover((1 << len(hard))-1)
    return Plan(price, 1+len(actions), dict(kind="coupled", actions=actions))


def synthesize(budget):
    cfg = budget.config
    if Fraction(cfg["target"])*MU <= 1:
        return unresolved("measure-induction", mu=str(MU), requires="q * mu > 1")
    observations = []
    if "consequence-alias" in cfg["inspect"]:
        observations.append(("consequence-alias",))
    if "pair-available" in cfg["inspect"]:
        observations.extend(("pair-available", j, p) for j in range(4) for p in (*HEADS, 7)
                            if p != HEADS[j])

    @lru_cache(None)
    def visit(remaining, left, alias, grants):
        if not budget.enter("coupled", [remaining, left, alias, grants]):
            return [unresolved("state-limit")]
        ans = [direct(cfg, alias, grants)]
        if left == cfg["limits"]["inspections"]:
            budget.checkpoint = ans[0]
        if left and not (cfg["mode"] == "reach" and ans[0].closed):
            for op in remaining:
                unused = tuple(test for test in remaining if test != op)
                outcomes = [0, *HEADS] if op[0] == "consequence-alias" else [0, 1]
                sons = [visit(unused, left-1, value if len(op) == 1 else alias,
                              tuple(sorted((*grants, op[1:]))) if value and len(op) == 3 else grants)
                        for value in outcomes]
                ans.extend(combine(sons, lambda parts: observation(
                    dict(kind="inspect", test=op, children=[dict(choice=c, child=p.node)
                                                            for c, p in zip(outcomes, parts)]),
                    parts, local=True)))
                if left == cfg["limits"]["inspections"]:
                    budget.checkpoint = frontier(ans)[0]
                if budget.pending:
                    break
        budget.record(kind="coupled", observations=remaining, alias=alias, available=grants,
                      trials=[p.summary() for p in ans])
        return frontier(ans)
    return visit(tuple(observations), cfg["limits"]["inspections"], None, ())[0]
