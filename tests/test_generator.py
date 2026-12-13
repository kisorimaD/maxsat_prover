"""Interactive frontier commands and independent batch generation."""

import json
import re
from pathlib import Path
import subprocess
import tempfile
import unittest

from stitch_certificate import assemble_certificate
from verifier.check import VerificationError, load_and_check


ROOT = Path(__file__).resolve().parents[1]


def run(cwd, commands, *args):
    return subprocess.run([str(ROOT / "maxsat_prover"), *(args or ("interactive",))], input=commands,
                          text=True, capture_output=True, cwd=cwd, timeout=30)


class GeneratorTests(unittest.TestCase):
    def test_interactive_scenario_filters_the_frontier(self):
        with tempfile.TemporaryDirectory() as directory:
            cwd = Path(directory)
            result = run(cwd, (ROOT / "solve.txt").read_text())
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(re.findall(r"Осталось \[([0-9]+)\]", result.stdout), ["1", "1", "0"])
            self.assertIn("В текущем рассмотрении [66] вариантов.", result.stdout)
            self.assertFalse((cwd / "pre_certificate.jsonl").exists())

    def test_batch_certificate(self):
        with tempfile.TemporaryDirectory() as directory:
            cwd = Path(directory)
            batch = run(cwd, "1.3803 3 2\n", "generate")
            self.assertEqual(batch.returncode, 0, batch.stderr)
            log, proof = cwd / "batch.jsonl", cwd / "proof.json"
            log.write_text(batch.stdout)
            assemble_certificate(log, proof)
            checker = load_and_check(proof)
            self.assertEqual(len(checker.vectors), 472)
            self.assertEqual(checker.assumptions, [])

    def test_worst_is_print_for_one_formula(self):
        with tempfile.TemporaryDirectory() as directory:
            cwd = Path(directory)
            result = run(cwd, "add x 3 1 singleton\nprintworst\nexit\n")
            indexed = run(cwd, "add x 3 1 singleton\nprint 0\nexit\n")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(indexed.returncode, 0, indexed.stderr)
            self.assertEqual(result.stdout, indexed.stdout)
            self.assertIn("( ¬x )[w4]", result.stdout)
            self.assertIn("x\t1\t2\t3\t4\t\n", result.stdout)
            self.assertIn("0\t?\t?\t?\tYES\t\n", result.stdout)
            self.assertIn("Branch vector: [4,1]", result.stdout)
            self.assertIn("Branching factor: 1.3802775691", result.stdout)
            self.assertEqual(result.stdout.count("Formula:"), 1)
            self.assertFalse((cwd / "pre_certificate.jsonl").exists())

    def test_print_uses_zero_based_indices(self):
        with tempfile.TemporaryDirectory() as directory:
            result = run(Path(directory), "add x 2 2 any\nprint 0\nexit\n")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Formula: 0", result.stdout)
            self.assertIn("( x ∨ T1 )[w1]", result.stdout)

    def test_select_degrees_and_templates(self):
        with tempfile.TemporaryDirectory() as directory:
            cwd = Path(directory)
            result = run(cwd, "add x 3 1 any\naddlit 3 1 SINGLETON\nsv\n000001\n"
                         "addpos y\n-x\n\ndrop 0\ntarget 0\nprint 0\nhead 3\nexit\n")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("3 1 SINGLETON", result.stdout)
            self.assertIn("( ¬x ∨ y ∨ T4 )[w4]", result.stdout)
            self.assertIn("( ¬y )[w7]", result.stdout)
            self.assertEqual(sum(line.startswith("( x") for line in result.stdout.splitlines()), 2)

    def test_simple_branch_filters_only_current_templates(self):
        with tempfile.TemporaryDirectory() as directory:
            cwd = Path(directory)
            result = run(cwd, "add x 3 1 any\nempty_divide 0 4\nsimple_branch\nprint 0\nexit\n")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Было отфильтровано [1]", result.stdout)
            self.assertIn("Осталось [1]", result.stdout)
            self.assertNotIn("с группировкой", result.stdout)
            self.assertEqual(result.stdout.count("Formula:"), 1)
            self.assertIn("( ¬x ∨ T4+ )[w4]", result.stdout)

    def test_manual_branch_over_target_is_still_printed(self):
        with tempfile.TemporaryDirectory() as directory:
            result = run(Path(directory), "add x 3 1 any\nprint 0\nbranch\nexit\n")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Branch vector: [3,1]", result.stdout)
            self.assertIn("Branching factor: 1.4655712319", result.stdout)
            self.assertIn("Осталось [1]", result.stdout)

    def test_addpos_selects_first_matching_tail_and_two_signed_high_degrees(self):
        with tempfile.TemporaryDirectory() as directory:
            cwd = Path(directory)
            result = run(cwd, "add root 3 1 any\naddpos neighbor\n-root\n\nhead 67\nexit\n")
            filtered = run(cwd, "add root 3 1 any\naddpos neighbor\n\nroot\nhead 67\nexit\n")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(filtered.returncode, 0, filtered.stderr)
            self.assertEqual(result.stdout, filtered.stdout)
            lines = result.stdout.splitlines()
            self.assertEqual(lines[1], "В текущем рассмотрении [67] вариантов.")
            self.assertIn("( ¬root )[w4]", lines[2])  # the selected tail can be empty
            self.assertTrue(all("( ¬root ∨ neighbor ∨ T4 )[w4]" in line for line in lines[3:]))
            degrees = {(line.count("neighbor") - line.count("¬neighbor"), line.count("¬neighbor"))
                       for line in lines[3:]}
            self.assertEqual(degrees, {(1, 2), (2, 1), (2, 2), (3, 1), (1, 3)})

    def test_addpos_without_match_keeps_the_formula(self):
        with tempfile.TemporaryDirectory() as directory:
            result = run(Path(directory), "add x 3 1 singleton\naddpos y\n-x\n\nhead 1\nexit\n")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.count("В текущем рассмотрении [1]"), 2)
            self.assertIn("( ¬x )[w4]", result.stdout)
            self.assertNotIn("y", result.stdout)

    def test_empty_divide_then_expose_tail_for_branching(self):
        with tempfile.TemporaryDirectory() as directory:
            result = run(Path(directory), "depth 0\nadd x 3 1 any\nempty_divide 0 4\nprint 0\nprint 1\n"
                         "addpos y\n-x\n\nprint 8\nbranch\nexit\n")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Теперь в рассмотрении [2]", result.stdout)
            self.assertIn("( ¬x )[w4]", result.stdout)
            self.assertIn("( ¬x ∨ T4+ )[w4]", result.stdout)
            self.assertIn("( ¬x ∨ y ∨ T4 )[w4]", result.stdout)
            self.assertEqual(re.findall(r"Branch vector: (\[[^\n]+\])", result.stdout), ["[4,1]", "[3,1]", "[3,2]"])
            self.assertIn("В текущем рассмотрении [67]", result.stdout)
            self.assertIn("Осталось [0]", result.stdout)

    def test_empty_divide_all_chooses_a_tail(self):
        with tempfile.TemporaryDirectory() as directory:
            result = run(Path(directory), "add x 3 1 any\nempty_divide -1\nhead 2\nexit\n")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Теперь в рассмотрении [2]", result.stdout)
            self.assertEqual(result.stdout.count("+ )["), 1)

    def test_experimental_commands_are_not_in_help(self):
        with tempfile.TemporaryDirectory() as directory:
            result = run(Path(directory), "help\nexit\n")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertNotRegex(result.stdout, r"\b(?:profile|audit|certificate)\b")

    def test_legacy_unweighted_format_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            proof = Path(directory) / "old.json"
            proof.write_text(json.dumps({"format": "maxsat-local-proof-v2", "target": {},
                                         "possible_degrees": [], "proof": {}}))
            with self.assertRaises(VerificationError):
                load_and_check(proof)
