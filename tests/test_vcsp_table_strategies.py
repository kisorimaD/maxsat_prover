"""Guarded Boolean actions and transfer across declarations."""

import unittest
from copy import deepcopy
from pathlib import Path

from vcsp.core import read
from vcsp.task_synthesis import library, transfer
from verifier.vcsp.dispatch import verify

ROOT = Path(__file__).resolve().parents[1]


def task(name):
    return read(ROOT / "tasks" / (name + ".json"))


class Rules(unittest.TestCase):
    def test_domain_and_scope(self):
        spec = task("binary")
        doc = library(spec)
        self.assertEqual(verify(doc)["scopes"], {"universal": 2, "conditional": 4, "declared": 1})
        cut = doc["entries"][-1]
        self.assertEqual(cut["guard"]["conditions"], spec["functions"]["pair"]["where"])
        del spec["functions"]["pair"]["where"]
        with self.assertRaises(ValueError):
            verify(doc)

    def test_transitivity_and_no_infinite_cancellation(self):
        spec = task("binary")
        pair = spec["functions"]["pair"]
        pair["where"] = [[["$a"], "<=", ["$b"]], [["$c"], ">=", ["$b"]]]
        entry = library(spec)["entries"][1]
        self.assertEqual(entry["guard"]["counts"], {"declared": 1, "conditional": 1})
        pair["where"] = [[["$a", "$b"], "<=", ["$c", "$b"]]]
        # b = infinity would make the premise true even if a > c.
        self.assertEqual(library(spec)["entries"][1]["guard"]["counts"], {"conditional": 2})

    def test_transfer_matrix(self):
        old = library(task("binary"))
        spec = task("max-cut")
        spec["functions"]["other"] = {"table": {"0": 1, "1": 0}, "negated": False}
        doc = transfer(old, spec)
        scopes = verify(doc, task=spec)["scopes"]
        self.assertEqual(scopes, {"impossible": 5, "universal": 2, "incompatible": 7})
        with self.assertRaises(ValueError):
            verify(doc, task=task("binary"))
        for change in (
            lambda d: d["results"].pop(),
            lambda d: d["results"][0].update(entry=False),
            lambda d: d["results"][-1]["guard"].update(scope="universal"),
            lambda d: d["source"]["entries"][0]["action"].pop(),
        ):
            broken = deepcopy(doc)
            change(broken)
            with self.assertRaises(ValueError):
                verify(broken)
