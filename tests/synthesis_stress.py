"""Check joint masses, concrete width cases and recovery on signed weighted inputs."""
import argparse
from collections import Counter
from fractions import Fraction
from pathlib import Path
from random import Random
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from priority.solve import mass
from search.synthesis.failures import frontier
from synthesis.io import save
from synthesis.language import WEIGHTED, encode, normalize, read_json, require
from synthesis.priority import Solver, cost, monomial, scenario
from synthesis.replay import check
from synthesis.weighted import Solver as Weighted, clean, read_wcnf
from verifier.v2.weighted_state import replay
from test_synthesis import oracle


def samples(count, rng):
    # Each type gives majority, minority and number of rare units.
    triple, unit, balanced, singleton = (2, 1, 0), (2, 1, 1), (2, 2, 0), (3, 1, 1)
    four, five, large = (3, 1, 0), (3, 2, 0), (4, 1, 1)
    families = [(unit,), (triple,), (triple, balanced), (singleton, triple), (singleton, unit),
                (singleton, balanced), (balanced,), (balanced, four), (four,), (singleton, triple, balanced),
                (five,), (large,), ((4, 1, 0),), (large, five), (large, singleton), ((4, 2, 0), (5, 1, 0), (4, 1, 0))]
    fixtures = [read_wcnf((ROOT/"tests/fixtures/priority"/(name+".wcnf")).read_text())
                for name in ("five-0", "mixed-g5", "cubic-4-3")]

    def generate(n, types, wide):
        remaining, rows = {}, []
        for j in range(1, n+1):
            a, b, units = rng.choice(types)
            x = rng.choice((-j, j))
            if units:
                rows.append((-x,))
            remaining[j] = [x]*a+[-x]*(b-units)
            rng.shuffle(remaining[j])
        while remaining:
            length = min(len(remaining), rng.choice([2]*5+[3, 3, 4, 5] if wide else [2]))
            names = sorted(remaining, key=lambda x: -len(remaining[x])*rng.random())[:length]
            rows.append(tuple(remaining[v].pop() for v in names))
            for v in names:
                if not remaining[v]:
                    del remaining[v]
        return rows

    for i in range(count):
        if i % 7 == 0:
            bodies = [c for c, _ in rng.choice(fixtures)]
            vs = sorted({abs(v) for c in bodies for v in c})
            image = {v: x*rng.choice((-1, 1)) for v, x in zip(vs, rng.sample(vs, len(vs)))}
            rows = [tuple(image[abs(v)]*(1 if v > 0 else -1) for v in c) for c in bodies]
            rng.shuffle(rows)
        else:
            rows = generate(rng.randint(7, 22), rng.choice(families), rng.choice([0, 1]))
        yield tuple((c, 1 if i % 3 == 0 else rng.randint(1, 2**rng.choice([4, 8, 64, 256]))) for c in rows)


def matched_case(parent, children, observation, cases):
    """Classify a concrete (4,3) or (6,1) by its common parent."""
    x, = observation["assignments"][0]
    widths = [len(c) for c, _ in parent if x in c]
    if observation["action"] == "cubic-branch":
        rare, = [len(c) for c, _ in parent if -x in c]
        require(widths == [2, 2] and rare in (2, 3), "unreachable cubic width or pivot unit")
        key = "cubic-branch/4/3"
        match, = [s for s in cases[key] if s["rare_width"] == rare]
        return key+f"/rare={rare}", match
    degree = Counter(abs(v) for c, _ in parent for v in c)
    live = {abs(v) for c, _ in children[0][1] for v in c}
    lost = sum(degree[v] == 3 for v in degree.keys()-live)
    k, t = widths.count(2), widths.count(3)
    key = f"singleton-branch/6/1/binary={int(k > 0)}/triples={lost}"
    match, = [s for s in cases[key] if (s["binary"], s["ternaries"]) == (k, t)]
    neighbours = {abs(v) for c, _ in parent if x in c for v in c if v != x}
    require(len(neighbours & live) >= match["survivors"], "fewer live neighbours than certified")
    return key+f"/count={k}/ternary={t}", match


class TripleChecks:
    """Compare actual first-step changes to the exact certified leaf for each input."""
    def __init__(self, folder):
        data = (folder/"blind/triples-fit/proof.jsonl").read_bytes()
        header, row, _ = data.splitlines()
        report = check(data, WEIGHTED)
        require(report["status"] == "verified" and "triple_interval" in report, "missing fitted root")
        self.cfg, self.tree = read_json(header)["config"], read_json(row)["tree"]
        self.solver = Weighted(self.cfg, self.tree)
        self.q = Fraction(self.cfg["target"])
        self.discount = Fraction(self.cfg["domain"]["discount"])
        self.leaves = {}
        self.hits, self.rules = Counter(), Counter()
        self.exact = self.extra = self.empty = 0
        self.maximum = Fraction(0)
        self.digest = report["tree_sha256"]
        for i, leaf in enumerate(report["leaves"]):
            # The physical clause index in the trace and the local slot
            # in the proof differ. The path uniquely determines that slot.
            key = encode([[step[0], step[-1]] if step[0] in ("empty-tail", "expose-neighbour") else step
                          for step in leaf["path"]])
            require(key not in self.leaves, "ambiguous triple path")
            self.leaves[key] = i, leaf

    def check(self, raw):
        _, parent, _ = clean(raw, degree_three=True)
        if not parent:
            self.empty += 1
            return
        _, trace = frontier(self.cfg, self.tree, parent)
        path, calls = [], []
        for e in trace:
            if e["event"] == "test":
                path.append([e["test"], "yes" if e["result"] else "no"])
            elif e["event"] == "select":
                path.append(["select", e["source"], e["method"]])
            elif e["event"] == "inspect":
                path.append([e["op"], e["choice"]])
            elif e["event"] == "normalized-call":
                calls.append((e["drop"], e["change"]))
        index, leaf = self.leaves[encode(path)]
        self.hits[index] += 1
        self.rules[leaf["action"]] += 1
        require(calls and all(d > 0 for d, _ in calls), "nondecreasing normalized call")
        price = sum(self.q**-d*self.discount**h for d, h in calls)
        require(price <= Fraction(leaf["cost"]) <= 1, f"leaf price exceeded at {index}")
        self.maximum = max(self.maximum, price)
        if "calls" in leaf:
            for (d, h), bound in zip(calls, leaf["calls"], strict=True):
                require(d >= bound["drop"], "missing local drop")
                if d == bound["drop"]:
                    self.exact += 1
                    require(h >= bound["change"], "lost too many triples at exact drop")
                else:
                    self.extra += 1
                    require(h >= -d-len(leaf["visible_triples"]), "lost too many triples during cleanup")

    def summary(self):
        return dict(tree_sha256=self.digest, leaves=len(self.hits), rules=self.rules, empty=self.empty,
                    local_exact=self.exact, local_extra=self.extra, maximum=str(self.maximum))


def run(folder, count, seed):
    proof = (folder/"priority-incidence/proof.jsonl").read_bytes()
    header, row, _ = proof.splitlines()
    require(read_json(header)["config"] == normalize(read_json((ROOT/"experiments/priority-incidence.json").read_bytes())),
            "unexpected experiment")
    report = check(proof, WEIGHTED)
    require(report["status"] == "conditional" and report["short_scenarios"] == 694, "missing incidence proof")
    tree = read_json(row)["tree"]
    cases = {r["id"]: r["scenarios"] for r in tree["short"]["branches"]}
    maximum = Fraction(report["short_maximum"])
    rules, hits, worst = Counter(), Counter(), {}
    full = 0
    triples = TripleChecks(folder)
    start = time.monotonic()
    with Solver(dict(tree, extension=dict(kind="fallback"))) as control, Solver(tree) as extended:
        for i, raw in enumerate(samples(count, Random(seed))):
            triples.check(raw)
            _, parent = control.clean(raw)
            if i % 7 == 0:
                replay(raw, control.last)
            for solver in (control, extended):
                obs = {}
                name, children = solver.step(parent, observation=obs)
                rules[name] += 1
                if not children:
                    continue
                point = solver.bases
                changes = scenario(parent, children, point)
                contributions = [mass(g, point)/mass(parent, point) for _, g in children]
                require(sum(contributions) == cost(point, changes), f"cost mismatch {seed}/{i}/{name}")
                ratio = max(contributions) if name == "split" else sum(contributions)
                require(ratio <= 1, f"mass increase {seed}/{i}/{name}")
                worst[name] = max(worst.get(name, 0), ratio)
                if not name.startswith("synthesized"):
                    extra = int(name.startswith(("pair", "one-port")))
                    require(all(b[-1] >= b[0]-extra for b in changes), f"width loss {seed}/{i}/{name}")
                    if len(children) == 2 and name != "split":
                        require(ratio <= maximum, f"short envelope violation {seed}/{i}/{name}")
                if name != "guard":
                    require(all(b[0] < 0 for b in changes), f"rank violation {seed}/{i}/{name}")
                drops = tuple(-b[0] for b in changes)
                if solver is control and ((name == "cubic" and drops == (4, 3)) or
                                           (name.startswith("mixed-singleton") and drops == (6, 1))):
                    key, entry = matched_case(parent, children, obs, cases)
                    hits[key] += 1
                    for j, powers in enumerate(entry["powers"]):
                        require(contributions[j] <= monomial(point, tuple(powers)), f"bad side {seed}/{i}/{key}/{j}")
            if full < 200 and len({abs(v) for c, _ in raw for v in c}) <= 9:
                expected = sum(w for _, w in raw)-oracle(raw)
                require(control.optimum(raw) == extended.assignment(raw)[0]
                        == triples.solver.solve(raw)["penalty"] == expected, f"optimum {seed}/{i}")
                full += 1
            if (i+1) % 3000 == 0:
                print(f"{i+1}/{count} inputs, {len(rules)} actions, {sum(hits.values())} refined cases", flush=True)
    if count >= 24000 and seed == 17072:
        require(full == 200 and all(any(k.startswith(f) for k in hits) for f in ("singleton", "cubic")),
                "incomplete stress coverage")
        require(triples.exact and triples.extra and "fold" in triples.rules and "cover" in triples.rules,
                "incomplete triple stress coverage")
    save(folder/"stress-incidence.json", dict(seed=seed, cases=count, oracles=full, rules=rules,
        refined=hits, worst={k: str(v) for k, v in worst.items()}, tree_sha256=report["tree_sha256"],
        triples=triples.summary(), seconds=time.monotonic()-start))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT/"obj/synthesis")
    parser.add_argument("--cases", type=int, default=24000)
    parser.add_argument("--seed", type=int, default=17072)
    args = parser.parse_args()
    require(args.cases > 0, "positive sample count required")
    run(args.out, args.cases, args.seed)
