"""Optional regression against the neighbouring research checkout."""

import json
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from pathlib import Path
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
REFERENCE = ROOT / "weighted_maxsat_np/minones"
if not REFERENCE.is_dir():
    REFERENCE = ROOT.parent / "weighted_maxsat_np/minones"
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(REFERENCE))
import synthesize

from minones.generate import PROFILE, search
from minones.solve import Solver, clean


def main():
    beta, mu = F(625, 1486), F(7611, 10000)
    cases = json.loads(PROFILE.read_text())["cases"]
    tables = search(ROOT / "maxsat_prover", cases, beta, mu)
    assert cases == json.loads(json.dumps(synthesize.CASES))
    for name, (clauses, old) in synthesize.CASES.items():
        score, _, rows, masks, _ = synthesize.local_rule(clauses, old, beta, mu)
        table = tables[name]
        assert score == F(*table["cost"]) and table["rows"] == rows
        assert masks == len({mask for _, mask, _ in table["candidates"]})
        print(name, score, rows, masks)
    with tempfile.TemporaryDirectory() as tmp:
        proof = Path(tmp) / "generated.jsonl"
        repair = Path(tmp) / "repair.json"
        subprocess.run(
            [
                ROOT / "maxsat_prover",
                "generate-v2",
                "--profile",
                "minones-v2",
                "--target",
                "2.3776",
                "--out",
                proof,
                "--terminal-out",
                repair,
            ],
            check=True,
        )
        solver = Solver(proof)
        path = Path(tmp) / "research.json"
        subprocess.run([sys.executable, REFERENCE / "synthesize.py", "--out", path], check=True)
        assert path.read_bytes() == (REFERENCE / "certificate.json").read_bytes()
        subprocess.run(
            [sys.executable, REFERENCE / "check_certificate.py", path, "--mutations"], check=True
        )

        # Drive the reference checks with the newly generated strategy.
        # Ignore the small test cap to exercise the actual logarithmic packets.
        import verify

        neg = json.loads(repair.read_bytes())["negative"]
        verify.solve = SimpleNamespace(
            clean=clean,
            Q=solver.q,
            MU=solver.mu,
            B=solver.beta,
            NEG={k: F(x) for k, x in neg.items()},
            POS=solver.pos,
            RULES={"orders": solver.orders},
            split_triples=solver.split_triples,
            packet_cover=solver.packet_cover,
            moves=solver.moves,
            row_score=solver.row_score,
            local_scores=solver.local_scores,
            solve=lambda f, k, cap, stats: solver.solve(f, k, stats),
        )
        print("Dispatcher", verify.dispatch_tests())
        print("Repair", verify.table_tests())
        print("Packet targets", verify.packet_tests())
        print("Exhaustive comparisons", verify.instance_tests(15000))


if __name__ == "__main__":
    main()
