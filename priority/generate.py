"""Compile a fixed policy and structural lemmas into finite proof obligations."""
from fractions import Fraction
import json
from pathlib import Path
import subprocess

from verifier.check import unique_json_object
from .derive import cases, bound
from .format import branch_id

ROOT = Path(__file__).resolve().parents[1]
POLICY = ROOT / "profiles/weighted_priority.json"


def fraction(x):
    return [x.numerator, x.denominator]


def dispatch(policy):
    nodes = {row[0]: row for row in policy["nodes"]}
    frontier = [("root", [])]
    while frontier:
        name, path = frontier.pop()
        if name not in nodes:
            yield name, path
            continue
        if len(path) >= len(nodes):
            raise ValueError("policy cycle")
        *_, yes, no = nodes[name]
        frontier.extend(((no, path + ["!" + name]), (yes, path + [name])))


def auxiliary(bases):
    q, a, b, c, u, v = bases
    yield "regime", [a/b**4, u/v, b, a/b]
    yield "ray", [1/(q*b*b*v), 1/(q*a*u), 1/(q*b*u)]
    yield "components", [1/(q*a*u*c)]
    for high in (False, True):
        for d in (1, 2):
            touched = 4 + 2*(d-1)
            if high:
                value = q**-d / (b*b*v)**touched
                ratio = 1/(q*(b*b*v)**2)
            else:
                removed = 1 if d == 1 else touched
                value = q**-d / (a**removed*u**(touched-2)*c)
                ratio = 1/(q*(a*u)**2)
            yield f"private-{int(high)}-{d}", [value, ratio]
    yield "guard", [b, 1/(q*(b*b*v)**3)]
    yield "binary", [2/(q**4*b**2)]
    yield "cover", [2/(q*b)**3, 1/(q*a*u)]
    for r in range(1, 4):
        yield f"phi-{r}", [Fraction((r+i)**3, 2**(r+2+i)) for i in (1, 2)]
    yield "phi-tail", [Fraction(5**3, 2*4**3)]


def generate(executable, target, policy_path=POLICY, *, coefficients=None):
    policy = json.loads(policy_path.read_text(), object_pairs_hook=unique_json_object)
    if policy != json.loads(POLICY.read_text()):
        raise ValueError("unsupported policy")
    if coefficients is None:
        coefficients = (".928115", ".983026", ".986330", ".983269", ".994559")
    bases = tuple(map(Fraction, (target, *coefficients)))
    if bases[0] <= 1:
        raise ValueError("target must exceed one")
    lemmas = json.loads((ROOT / "profiles/priority_lemmas.json").read_text())
    yield dict(kind="header", format="local-proof-v2", profile=policy["profile"], origin="derived",
               objective=policy["objective"], policy=policy, bases=dict(zip("qABCUV", map(fraction, bases))),
               lemmas=lemmas)
    raw = subprocess.check_output([executable, "priority-effects"], text=True)
    tables = {}
    for row in map(json.loads, raw.splitlines()):
        tables[row["type"], row["slots"]] = row["counts"]
        yield dict(kind="supports", id=f'{row["type"]}/{row["slots"]}', **row)
    for name, tests in auxiliary(bases):
        item = dict(kind="induction", id=name, checks=list(map(fraction, tests)))
        if name.startswith("phi-") and name != "phi-tail":
            r = int(name[-1])
            item["drops"] = [[r+3, r+3], [r+1, r+4]]
        yield item
    for action, path in dispatch(policy):
        families = {"large": ["large", "large-unit", "large-rare"],
                    "cubic-branch": ["cubic-branch", "cubic-unit"]}.get(action, [action])
        decision = "decision/" + path[-1]
        yield dict(kind="decision", id=decision, action=action, path=path)
        if action in ("tiny", "split", "guard-delete", "one-port", "pair-reduce", "cover",
                      "binary", "impossible"):
            continue
        for family in families:
            for l, r, obs in cases(family):
                effects, costs = zip(*(bound(family, l, r, obs, side, tables, bases) for side in range(2)))
                high = family.startswith(("five", "large"))
                modes = ["high", "switch"] if high else ["low"]
                yield dict(kind="branch", id=branch_id(family, (l, r), obs), decision=decision,
                           family=family, drops=[l, r], observations=obs,
                           regimes=[[a, b] for a in modes for b in modes],
                           rays=[i for i, d in enumerate((l, r)) if d == 9],
                           effects=effects, cost=fraction(sum(costs)))
    yield dict(kind="root", child="root")
