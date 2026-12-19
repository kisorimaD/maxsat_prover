"""The offline A–D comparison must preserve the checks made on exact prices."""
from fractions import Fraction
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from search.ablation import compare_observations
from visualizer.ablation import main, model, page


KEY = "m=4/2+1,2+1"


def example():
    # 2/q and 4/q² are distinct even though both round to 1 in binary64.
    q = Fraction(2) + Fraction(1, 10**19)
    data = dict(q=str(q), source_classes=1, summary={}, series={}, classwise={})
    for name in ("A", "B", "C", "D", "D-fold"):
        drops = [2]*4 if name == "D-fold" else [1, 1]
        op = "group-cover" if name == "D-fold" else "assign-both"
        row = dict(cost=str(sum(q**-d for d in drops)), inputs=1, closed=True, obligations=0,
                   actions={op: 1}, worst=[dict(event="action", action=op, drops=drops, names=[1, 2])])
        data["summary"][name] = dict(inputs=1, maximum=row["cost"])
        data["series"][name] = {KEY: row}
        data["classwise"][name] = {KEY: dict(row, candidate=f"{name}/classes/0/candidate.jsonl")}
    return data


class AblationView(unittest.TestCase):
    def test_compare_inputs_at_equal_budget(self):
        x = dict(event="inspect", op="expose-neighbour", site=0)
        y = dict(event="inspect", op="empty-tail", site=1)
        step = dict(event="action", action="group-cover", drops=[1])
        first, second = [([1], 1)], [([-1], 1)]
        original = [(Fraction(1, 2), [x, y, step], "group-cover", first),
                    (Fraction(3, 4), [y, step], "group-cover", second)]
        alternative = [(Fraction(1), [x, step], "group-cover", first),
                       (Fraction(4, 5), [step], "group-cover", second)]
        for optimization in ("optimal-on-declared-bench", "interrupted"):
            info = dict(cost="3/4", optimization="optimal-on-declared-bench")
            other = dict(cost="1", optimization=optimization)
            compare_observations(info, original, {"empty-tail": (other, alternative)}, True)
            self.assertEqual(info["without"]["empty-tail"]["saved"], 2)
            self.assertEqual(info["useful_example"]["input"], second)
            self.assertEqual(info["first_useful"], y)
            self.assertEqual(info["necessary_for_optimum"], [] if optimization == "interrupted" else ["empty-tail"])
        with self.assertRaisesRegex(ValueError, "different inputs"):
            compare_observations(info, original, {"empty-tail": (other, alternative[::-1])}, False)

    def test_exact_order(self):
        data = model(example())
        left, right = [data["series"][n][KEY]["cost"] for n in ("A", "D-fold")]
        self.assertEqual(float(Fraction(left)), float(Fraction(right)))
        self.assertLess(data["rank"][right], data["rank"][left])
        self.assertLess(data["rank"][left], data["rank"]["1"])

    def test_report_and_paths_are_bound(self):
        for key, value in (("cost", "1"), ("inputs", 2), ("closed", False), ("actions", {}),
                           ("worst", []), ("obligations", 1), ("candidate", "../candidate.jsonl")):
            data = example()
            data["classwise"]["C"][KEY][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                page(data)
        data = example()
        data["summary"]["D"]["maximum"] = "1"
        with self.assertRaisesRegex(ValueError, "summary"):
            page(data)
        data = example()
        del data["classwise"]["B"][KEY]
        with self.assertRaisesRegex(ValueError, "source classes"):
            page(data)

    def test_standalone_round_trip(self):
        data = example()
        data["series"]["A"][KEY]["comment"] = "</script><script>1</script>"
        with TemporaryDirectory() as work:
            folder = Path(work)
            (folder/"report.json").write_text(json.dumps(data))
            main(["--dir", work])
            html = (folder/"index.html").read_text(encoding="utf-8")
            self.assertNotIn(data["series"]["A"][KEY]["comment"], html)
            embedded = html.split('id="data">', 1)[1].split("</script>", 1)[0]
            self.assertEqual(json.loads(embedded), model(data))
            self.assertNotIn("<script src=", html)


if __name__ == "__main__":
    unittest.main()
