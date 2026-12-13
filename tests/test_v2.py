from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from stitch_certificate import assemble_certificate
from test_generator import ROOT, run
from verifier.check import load_and_check
from verifier.v2 import PROFILE, verify


class CompatibilityProof(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.cwd = Path(tmp.name)
        cls.path = cls.cwd / "proof.jsonl"
        batch = run(cls.cwd, "", "generate-v2", "--target", "13803/10000",
                    "--profile", PROFILE, "--out", str(cls.path))
        if batch.returncode or batch.stdout:
            raise AssertionError(batch.stderr)
        cls.lines = cls.path.read_text().splitlines()

    def test_every_bound_matches_v1(self):
        batch = run(self.cwd, "1.3803 3 2\n", "generate")
        self.assertEqual(batch.returncode, 0, batch.stderr)
        log, path = self.cwd / "v1.jsonl", self.cwd / "v1.json"
        log.write_text(batch.stdout)
        assemble_certificate(log, path)
        legacy = load_and_check(path)
        report, costs = verify(self.lines)
        self.assertEqual(report["status"], "conditional")
        self.assertEqual(report["lemmas"][0]["id"], "matching-v1")
        self.assertEqual(len(costs), 472)
        self.assertEqual(costs, {k: legacy.weight(v)[0] for k, v in legacy.vectors.items()})

    def test_invalid_certificates(self):
        nodes = list(map(json.loads, self.lines))
        branch = next(i for i, n in enumerate(nodes) if n["kind"] == "branch")
        inspect = next(i for i, n in enumerate(nodes) if n["kind"] == "inspect")
        cover = next(i for i, n in enumerate(nodes) if n["kind"] == "cover")
        child = nodes[branch]["alternatives"][0]["child"]
        index = next(i for i, n in enumerate(nodes) if n.get("id") == child)
        edge = ["alternatives", 0]
        mutations = [
            (0, ["bases", "q", 1], 0), (0, ["profile"], "unknown"),
            (branch, edge + ["powers"], [2]), (branch, edge + ["powers"], [-2, 0]),
            (branch, edge + ["offset"], {"integer": "0"}),
            (branch, edge + ["child"], nodes[branch]["id"]),
            (branch, edge + ["child"], 999999), (branch, ["cost"], [1, 1]),
            (branch, ["kind"], "pure"), (branch, ["extra"], True),
            (index, ["formula", "next_id"], 1000),
            (inspect, ["children"], nodes[inspect]["children"][1:]),
            (cover, edge + ["rows"], []),
            (-2, ["cases"], nodes[-2]["cases"][:-1]),
            (-2, ["strict", 0], [1, 1]), (-3, ["lemma"], "unregistered"),
            (1, ["id"], nodes[2]["id"]),
        ]
        for i, path, value in mutations:
            with self.subTest(i=i, path=path, value=str(value)[:20]):
                lines = self.lines.copy()
                record = obj = json.loads(lines[i])
                for part in path[:-1]:
                    obj = obj[part]
                obj[path[-1]] = value
                lines[i] = json.dumps(record)
                with self.assertRaises(ValueError):
                    verify(lines)

        bad = self.lines.copy()
        bad[branch] = json.dumps(dict(id=nodes[branch]["id"], kind="call",
                                      formula=nodes[branch]["formula"], cost=[1, 1]))
        with self.assertRaisesRegex(ValueError, "without progress"):
            verify(bad)
        with self.assertRaisesRegex(ValueError, "unreachable"):
            verify(self.lines[:-1] + [json.dumps(dict(nodes[1], id=999999)), self.lines[-1]])
        with self.assertRaisesRegex(ValueError, "duplicate JSON"):
            verify(['{"kind":"header",' + self.lines[0][1:]])

    def test_failed_search_preserves_output(self):
        out, log = self.cwd / "previous.jsonl", self.cwd / "open.jsonl"
        out.write_text("previous")
        batch = run(self.cwd, "", "generate-v2", "--target", "1.30275", "--out", str(out),
                    "--unresolved", str(log))
        self.assertNotEqual(batch.returncode, 0)
        self.assertEqual(batch.stdout, "")
        self.assertEqual(out.read_text(), "previous")
        families = Counter(json.loads(line)["family"] for line in log.read_text().splitlines())
        self.assertEqual(families, dict(strict=2, balanced22=111, minority21=4))

    def test_cli_report(self):
        report = self.cwd / "result.json"
        for name, status in [(self.path, "conditional"), (self.cwd / "invalid", "incomplete")]:
            if name != self.path:
                name.write_text(self.lines[0])
            result = subprocess.run([sys.executable, ROOT / "verify_certificate_v2.py", name,
                                     "--profile", PROFILE, "--report", report], capture_output=True)
            self.assertEqual(result.returncode == 0, status == "conditional")
            self.assertEqual(json.loads(report.read_text())["status"], status)
