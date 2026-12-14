"""Fixed analytic dependencies for stage-five proofs. No search imports."""

import json
from pathlib import Path

from ..formula import require_fields
from . import SIGNED_PROFILE

STATEMENTS = {
    "component-structure-v1": (
        "positive triples, groups of at most three active pairs, §§1–6",
        "After star and double-overlap reductions the intersection graph is simple subcubic. The edge schedule leaves the claimed low-degree vertex or closes a cycle or parallel group. Removed triples stay in the restricted formula.",
    ),
    "support-projection-v1": (
        "delayed labels, disjoint blocks and projections, §§7–8",
        "Synchronizing support enumeration retains an optimum on O(delta,L)(k) variables. Logarithmic packet rounding and sequential parameter schedules have polynomial space and overhead 2^(delta k + (k+1) log2(q)/(L+1) + o(k)) for arbitrarily small delta and large fixed L.",
    ),
    "subexponential-3sat-v1": (
        "arbitrary-density 3-CNF on N variables with M clauses",
        "Assume deterministic SAT in 2^o(N) poly(N+M) time and polynomial space, as required in research-minones-derivation §5.1. Self-reduction reuses the space. The bundled DPLL supplies no such guarantee.",
    ),
    "signed-structure-v1": (
        "signed frontier §§3–5, positive rewards at most A and penalty magnitudes at least B",
        "After the mixed-polarity tests, protected groups are isolated and have at most two pivots. A paid double group needs only 10,01,11. Free three-set pivots give residual credit Phi <= Phi0 under pure elimination and resolution.",
    ),
    "independent-skip-v1": (
        "minimum-degree closed-neighbourhood branching",
        "Included vertices and skipped centres remain independent. Making all of them false and randomly assigning free pivots bounds skipped weight by sum w_C 2^(-d_C). Hence tau times skips is at most p-Phi0.",
    ),
    "matching-v1": (
        "sets of size at most two with individual penalties",
        "Positive savings relative to singleton prices form a maximum weight matching problem solvable in polynomial time and space.",
    ),
}


def replay_experiment(profile, records):
    header = next(records, None)
    expected = json.loads(
        (Path(__file__).resolve().parents[2] / "profiles" / (profile + ".json")).read_bytes()
    )
    if header != dict(kind="header", format="local-proof-v2", **expected):
        raise ValueError("unregistered experiment or dependency")
    node = next(records, None)
    require_fields(node, {"kind", "proof"}, "experiment")
    if (
        node["kind"] != "strategy"
        or next(records, None) != {"kind": "root", "child": "strategy"}
        or any(True for _ in records)
    ):
        raise ValueError("invalid experiment stream")
    if profile == SIGNED_PROFILE:
        from .signed import frontier as replay
    else:
        from .components import replay
    try:
        result = replay(node["proof"])
    except (KeyError, TypeError, ZeroDivisionError, IndexError) as error:
        raise ValueError("invalid strategy data") from error
    return dict(
        **result,
        profile=profile,
        origin="synthesized",
        status="conditional",
        open=0,
        nodes=1,
        policy=expected["policy"],
        lemmas=[
            dict(id=k, scope=STATEMENTS[k][0], statement=STATEMENTS[k][1], nodes=["strategy"])
            for k in expected["lemmas"]
        ],
    ), {}
