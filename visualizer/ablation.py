"""Standalone comparison of the checked runs produced by search.ablation."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import re

from synthesis.io import publish
from synthesis.language import ROOT, read_json, require


def check_row(row, q, size):
    price = Fraction(row["cost"])
    require(str(price) == row["cost"] and row["closed"] is (price <= 1),
            "inconsistent class price")
    require(type(row["inputs"]) is int and row["inputs"] == size > 0, "different class sizes")
    count = row["obligations"]
    require(type(count) is int and 0 <= count <= size and (count == 0) == row["closed"],
            "inconsistent open obligations")
    actions = row["actions"]
    require(all(type(n) is int and n > 0 for n in actions.values()) and sum(actions.values()) == size,
            "inconsistent action counts")
    require(row["worst"] and row["worst"][-1]["event"] == "action", "missing final action")
    last = row["worst"][-1]
    require(last["action"] in actions and last["drops"] and
            all(type(d) is int and 1 <= d <= 6 for d in last["drops"]) and
            price == sum(q**-d for d in last["drops"]), "incorrect worst path")
    return price


def model(report):
    """Use exact prices for ordering and classification, even in the browser."""
    data = {key: report[key] for key in ("q", "summary", "series", "classwise")}
    names = set(data["summary"])
    q = Fraction(data["q"])
    require(q > 1, "invalid target")
    require({"A", "B", "C", "D", "D-fold"} <= names and
            all(re.fullmatch(r"A|B(?:-frozen)?|(?:C|D(?:-fold|-fixed|-range|-frozen)?)"
                             r"(?:-without-(?:empty-tail|expose-neighbour))?", n)
                for n in names), "unknown experiment name")
    classes = sorted(data["series"]["A"])
    require(len(classes) == report["source_classes"] > 0, "missing source class")
    prices = {Fraction(1)}
    for mode in ("series", "classwise"):
        require(data[mode].keys() == names, "inconsistent experiment list")
        for name, results in data[mode].items():
            require(sorted(results) == classes, "different source classes")
            peak = Fraction()
            for i, key in enumerate(classes):
                row = results[key]
                price = check_row(row, q, data["series"]["A"][key]["inputs"])
                for op, item in row.get("without", {}).items():
                    variant = f"{name}-without-{op}"
                    counts = [item[k] for k in ("saved", "lost", "equal")]
                    require(variant in names and item["cost"] == data[mode][variant][key]["cost"]
                            and all(type(n) is int and n >= 0 for n in counts) and sum(counts) == row["inputs"],
                            "inconsistent observation comparison")
                if "useful_example" in row:
                    case = row["useful_example"]
                    require(row["first_useful"] in case["path"] and
                            Fraction(case["cost"]) < Fraction(case["without"]), "incorrect improvement witness")
                if mode == "classwise":
                    require(row["candidate"] == f"{name}/classes/{i}/candidate.jsonl",
                            "unexpected class certificate")
                prices.add(price)
                peak = max(peak, price)
            if mode == "series":
                summary = data["summary"][name]
                require(sum(r["inputs"] for r in results.values()) == summary["inputs"] and
                        str(peak) == summary["maximum"], "inconsistent summary")
    data["rank"] = {str(q): i for i, q in enumerate(sorted(prices))}
    return data


def page(report):
    content = json.dumps(model(report), sort_keys=True, ensure_ascii=False, separators=(",", ":"), allow_nan=False)
    template = Path(__file__).with_suffix(".html").read_text(encoding="utf-8")
    return template.replace("/*data*/", content.replace("<", r"\u003c"))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dir", type=Path, default=ROOT/"obj/synthesis/ablation",
                        help="directory containing report.json and the candidates")
    folder = parser.parse_args(argv).dir
    publish(folder/"index.html", page(read_json((folder/"report.json").read_bytes())))


if __name__ == "__main__":
    main()
