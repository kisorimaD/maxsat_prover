"""Install a verified coupled subtree in the existing Min-Ones interpreter."""
from fractions import Fraction
from pathlib import Path

from .language import MINONES, read_json, require
from .replay import check


def load(path, q, mu, verification=None):
    data = Path(path).read_bytes()
    report = check(data, MINONES)
    require(report["status"] == "verified" and Fraction(report["q"]) == q and Fraction(report["mu"]) == mu,
            "coupled rule incompatible with dispatcher")
    if verification is not None:
        verification.update({k: report[k] for k in ("status", "scope", "tree_sha256", "seconds", "peak_kib")})
    root = read_json(data.splitlines()[1])["tree"]

    def actions(names):
        node = root
        while node["kind"] == "inspect":
            test = node["test"]
            if test[0] == "consequence-alias":
                result = next((h for h in (2, 3, 5, 6) if names[6] == names[h-1]), 0)
            else:
                _, j, v = test
                result = int(names[v-1] not in names[7+2*j:9+2*j])
            node = next(e["child"] for e in node["children"] if e["choice"] == result)
        return node["actions"]
    return actions
