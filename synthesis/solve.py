"""Execute a checked synthesis result on a concrete all-soft WCNF."""
import argparse
import json
from pathlib import Path
import sys
import time

from .io import peak_kib, save, writer
from .language import WEIGHTED, encode, read_json, require
from .replay import check
from .weighted import Solver, read_wcnf


def load(path, *, verification=None):
    data = path.read_bytes()
    report = check(data, WEIGHTED)
    require(report["status"] in ("verified", "conditional"), "incomplete certificate")
    if verification is not None:
        verification.update({k: report[k] for k in ("status", "scope", "tree_sha256", "seconds", "peak_kib")})
    header, row, _ = data.splitlines()
    return read_json(header)["config"], read_json(row)["tree"]


class Trace:
    """Accept events from the v3 interpreter and JSON lines from Priority."""
    def __init__(self, destination):
        self.destination = destination

    def append(self, event):
        if hasattr(self.destination, "append"):
            self.destination.append(event)
        else:
            self.destination.write(encode(event)+"\n")

    def write(self, text):
        # Priority emits one JSON value with print(..., file=trace).
        if text.strip():
            self.append(json.loads(text))
        return len(text)


def solve(proof, wcnf, trace=None):
    verification = {}
    config, tree = load(proof, verification=verification)
    start = time.monotonic()
    rows = read_wcnf(wcnf.read_text())
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 64*len(rows)+500))
    output = Trace(trace) if trace is not None else None
    if config["domain"]["kind"] == "priority":
        from .priority import Solver as Priority
        with Priority(tree, output) as solver:
            penalty, true = solver.assignment(rows)
        result = dict(reward=sum(w for _, w in rows)-penalty, penalty=penalty, true=true)
    else:
        result = Solver(config, tree, output).solve(rows)
    result.update(seconds=time.monotonic()-start, peak_kib=peak_kib(), verification=verification)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path)
    parser.add_argument("wcnf", type=Path)
    parser.add_argument("--trace", type=Path)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    paths = [p.resolve() for p in (args.proof, args.wcnf, args.trace, args.report) if p]
    if len(set(paths)) != len(paths):
        parser.error("use distinct input and output paths")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    try:
        if args.trace:
            with writer(args.trace) as stream:
                result = solve(args.proof, args.wcnf, stream)
        else:
            result = solve(args.proof, args.wcnf)
        if args.report:
            save(args.report, result)
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    print(json.dumps(result))


if __name__ == "__main__":
    main()
