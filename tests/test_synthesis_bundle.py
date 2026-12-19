"""Reproducible offline replay from the verifier allow-list alone."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from zipfile import ZipFile

from search.bundle import package
from search.synthesize import run
from synthesis.language import normalize
from test_synthesis import config


class Bundle(unittest.TestCase):
    def test_isolated_positive_and_negative_controls(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            cfg = config("weighted-31")
            run(normalize(cfg), folder/"complete")
            cfg["limits"]["inspections"] = 0
            run(normalize(cfg), folder/"blind/partial")
            names = ["complete", "blind/partial"]
            path, count = package(folder, names)
            first = path.read_bytes()
            self.assertEqual(count, 2)
            self.assertEqual(package(folder, ["blind/partial", "complete", "blind/partial"])[0].read_bytes(), first)
            with ZipFile(path) as archive:
                self.assertIsNone(archive.testzip())
                for name in archive.namelist():
                    self.assertTrue(name.startswith("replay-v3/") and ".." not in Path(name).parts)
                    self.assertNotIn("/search/", name)
                    self.assertNotIn("history", name)
                    self.assertNotIn("solve.py", name)
                archive.extractall(work)
            root = folder/"replay-v3"
            command = [sys.executable, "-B", "-E", "-S", "recheck.py", "--all"]
            receipt = subprocess.check_output(command, cwd=root, text=True)
            self.assertIn("Replayed 2", receipt)
            self.assertIn("incomplete", receipt)
            (root/"examples/blind/partial/candidate.jsonl").write_text("null\n")
            proc = subprocess.run(command, cwd=root, capture_output=True, text=True)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("damaged file", proc.stderr)
            # An old published incumbent must never be labelled as the new candidate.
            (folder/"complete/proof.jsonl").write_text("null\n")
            with self.assertRaisesRegex(ValueError, "stale run"):
                package(folder, names)
            self.assertEqual(path.read_bytes(), first)
            for name in ("../other", "blind/../other", "/root", "blind//partial", "blind/./partial"):
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, "directory name"):
                    package(folder, [name])
