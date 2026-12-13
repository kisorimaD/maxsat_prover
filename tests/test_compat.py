import json
from pathlib import Path
import tempfile
import unittest

from test_generator import run
from stitch_certificate import assemble_certificate
from verifier.check import load_and_check


class Compatibility(unittest.TestCase):
    def test_pinned_runs(self):
        fixture = Path(__file__).parent / "fixtures/v1/runs.json"
        for command, expected in json.loads(fixture.read_text()).items():
            with self.subTest(command=command), tempfile.TemporaryDirectory() as directory:
                cwd = Path(directory)
                batch = run(cwd, command + "\n", "generate")
                if "profile" not in expected:
                    self.assertNotEqual(batch.returncode, 0)
                    self.assertEqual(batch.stdout, "")
                    self.assertEqual(batch.stderr.count("Unresolved strict"), expected["strict"])
                    self.assertEqual(batch.stderr.count("Unresolved (2,1)"), expected["minority21"])
                    self.assertIn(f'\n{expected["balanced22"]} unresolved balanced leaves', batch.stderr)
                    continue
                self.assertEqual(batch.returncode, 0, batch.stderr)
                log, proof = cwd / "batch.jsonl", cwd / "proof.json"
                log.write_text(batch.stdout)
                assemble_certificate(log, proof)
                checker = load_and_check(proof)
                self.assertEqual(checker.profile, expected["profile"])
                self.assertEqual(len(checker.vectors) - 2, expected["leaves"])
                self.assertEqual(checker.inspections, expected["inspections"])
                if "nodes" in expected:
                    self.assertEqual(checker.nodes, expected["nodes"])
