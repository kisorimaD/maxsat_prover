"""Bounded search with a separately replayable incumbent for each profile."""

import argparse
import hashlib
import json
import os
import random
import resource
import subprocess
import sys
import time
from fractions import Fraction as F
from pathlib import Path

from verifier.v2 import COMPONENTS_PROFILE as COMPONENTS
from verifier.v2 import MINONES_PROFILE as MINONES
from verifier.v2 import PRIORITY_PROFILE as WEIGHTED
from verifier.v2 import SIGNED_PROFILE as SIGNED
from verifier.v2 import verify
from verify_certificate_v2 import publish

ROOT = Path(__file__).resolve().parents[1]
EXE = ROOT / "maxsat_prover"
MODES = {
    WEIGHTED: "fit-measure",
    MINONES: "recover-coupled",
    COMPONENTS: "components",
    SIGNED: "frontier",
}
TEMPLATES = {WEIGHTED: 667, MINONES: 7, COMPONENTS: 6, SIGNED: 20}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def stream(rows):
    return b"".join((json.dumps(r, sort_keys=True, separators=(",", ":")) + "\n").encode() for r in rows)


def experiment(profile, proof):
    config = json.loads((ROOT / "profiles" / (profile + ".json")).read_bytes())
    return [
        dict(kind="header", format="local-proof-v2", **config),
        dict(kind="strategy", proof=proof),
        dict(kind="root", child="strategy"),
    ]


def propose(profile, depth, tau, log):
    if profile == COMPONENTS:
        from .components import generate

        yield "fractional-covers", experiment(profile, generate())
    elif profile == SIGNED:
        from .signed import generate

        proof = generate(tau)
        for ref in proof["refinements"]:
            log.append(dict(reason="tail-dependent", **ref))
        yield "conflict-graph", experiment(profile, proof)
    elif profile == MINONES:
        from minones.generate import generate

        from .coupled import BETA, MU, recover, semantics

        for limit in range(1, min(3, depth) + 1):
            cost, actions, stats = recover(limit)
            trial = dict(depth=limit, cost=str(cost), **stats)
            if cost > 1:
                rows, options = semantics()
                trial.update(
                    reason="expensive-cover",
                    complete=True,
                    universe=rows,
                    candidates=[
                        [str(mask), pins, pairs, str(BETA ** len(pins) * MU ** len(pairs))]
                        for mask, pins, pairs in options
                        if len(pins) <= limit
                    ],
                )
                log.append(trial)
                continue
            log.append(dict(reason="covered", **trial))
            yield (
                "coupled",
                list(generate(EXE, "2.3776", ROOT / "profiles/minones-search.json", recovered=actions)),
            )
            return
    else:
        from priority.generate import POLICY, generate
        from priority.solve import Solver

        from .optimize import fit
        from .policy import restore_policy
        from .witness import active, contact, repeat

        with Solver() as solver:
            counterexample = contact(solver)
            log.append(dict(reason="priority-counterexample", **counterexample))
            log.append(dict(reason="ring", **repeat(solver, min(depth, 8))))
            restored = restore_policy(POLICY.read_bytes(), counterexample["trials"])
            if json.loads(restored) != json.loads(POLICY.read_bytes()):
                raise ValueError("new policy needs all leaves rederived")
            point, dual, cuts = fit(EXE, restored)
            log.append(dict(reason="separation", rounds=cuts, bases=list(map(str, point))))
            # Rounded working target, then the independently certified upper end.
            for name, q in [("working", F(5211, 4000)), ("fitted", point[0])]:
                rows = list(generate(EXE, q, coefficients=point[1:]))
                if name == "fitted":
                    probes = active(solver, rows, point)
                    if set(dual["weights"]) != {k for w in probes.values() for k in w["nodes"]}:
                        raise ValueError("dual support differs from concrete witnesses")
                    log.append(dict(reason="active", examples=probes))
                    rows.insert(-1, dual)
                yield name, rows


def value(report):
    q = report["q"]
    return F(*q) if type(q) is list else F(q)


def run(args):
    out = Path(args["out"])
    profile = args["profile"]
    log = []
    start = time.monotonic()
    proof = out / "proof.jsonl"
    incumbent = None
    if proof.exists():
        incumbent, _ = verify(proof.read_bytes().splitlines(), profile)
        if profile == SIGNED and F(incumbent["tau"]) != F(args["tau"]):
            raise ValueError("use a separate directory for each penalty ratio")

    def record():
        publish(out / "history.json", (json.dumps(log, indent=2) + "\n").encode())

    limited = TEMPLATES[profile] > args["templates"] or args["depth"] < 1
    if limited:
        log.append(dict(reason="template or depth limit", remaining=[args["mode"]]))
    else:
        random.seed(args["seed"])
        for name, rows in propose(profile, args["depth"], F(args["tau"]), log):
            data = stream(rows)
            record()
            try:
                report, _ = verify(data.splitlines(), profile)
            except ValueError as exc:
                log.append(dict(candidate=name, reason=str(exc)))
                continue
            if name == "working":
                publish(out / "working.jsonl", data)
            if (
                incumbent is None
                or value(report) < value(incumbent)
                or (
                    value(report) == value(incumbent)
                    and (
                        ("dual" in report and "dual" not in incumbent)
                        or (
                            "coupled" in report.get("synthesized", [])
                            and "coupled" not in incumbent.get("synthesized", [])
                        )
                    )
                )
            ):
                publish(proof, data)
                incumbent = report
                log.append(dict(candidate=name, result="accepted", q=str(value(report))))
            else:
                log.append(dict(candidate=name, result="incumbent retained", q=str(value(report))))
    record()
    for entry in log:
        if "wcnf" in entry:
            publish(out / "priority-counterexample.wcnf", entry["wcnf"].encode())
    if (
        limited
        or incumbent is None
        or (profile == MINONES and args["depth"] < 3)
        or (profile == WEIGHTED and "dual" not in incumbent)
    ):
        return dict(status="incomplete", open=1, remaining=[args["mode"]])
    if profile == MINONES and "coupled" not in incumbent["synthesized"]:
        return dict(status="incomplete", open=1, remaining=["coupled"])
    comparison = {}
    if profile == WEIGHTED:
        contact = next(r for r in log if r.get("reason") == "priority-counterexample")
        comparison = dict(
            baseline="5211/4000",
            fitted=str(value(incumbent)),
            orders=contact["trials"],
            ring=next(r for r in log if r.get("reason") == "ring"),
            active=next(r["examples"] for r in log if r.get("reason") == "active"),
        )
    if profile == MINONES:
        comparison = dict(
            before="manual five branches",
            after=incumbent["costs"]["coupled"],
            trials=[dict(depth=t["depth"], cost=t["cost"]) for t in log if "depth" in t],
        )
    return dict(
        **incumbent,
        comparison=comparison,
        proof_sha256=digest(proof.read_bytes()),
        seconds=time.monotonic() - start,
        peak_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    )


def worker():
    args = json.load(sys.stdin)
    limit = args["memory_mib"] * 1024**2
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
    print(json.dumps(run(args)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=MODES, required=True)
    parser.add_argument("--mode", choices=MODES.values())
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--depth", type=int, default=8)
    parser.add_argument("--templates", type=int, default=1000)
    parser.add_argument("--seconds", type=float, default=240)
    parser.add_argument("--memory-mib", type=int, default=4096)
    parser.add_argument("--tau", default="3")
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    args.mode = args.mode or MODES[args.profile]
    if args.mode != MODES[args.profile]:
        parser.error("mode does not match profile")
    if min(args.seconds, args.memory_mib) <= 0 or min(args.depth, args.templates) < 0:
        parser.error("invalid limits")
    try:
        if F(args.tau) <= 0:
            raise ValueError()
    except (ValueError, ZeroDivisionError):
        parser.error("expected a positive rational tau")
    out = Path(args.out)
    out.mkdir(exist_ok=True, parents=True)
    sources = [p for p in sorted((ROOT / "profiles").glob("*.json")) if p.name != "minones.json"]
    if args.profile == WEIGHTED:
        sources += sorted((ROOT / "tests/fixtures/priority").glob("*.wcnf"))
    inputs = {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in sources}
    config = dict(
        language="local-search-v1", order="deterministic lexicographic", inputs=inputs, **vars(args)
    )
    publish(out / "config.json", json.dumps(config, indent=2).encode())
    try:
        proc = subprocess.run(
            [sys.executable, "-m", "search.driver", "--worker"],
            input=json.dumps(config),
            text=True,
            capture_output=True,
            timeout=args.seconds,
            env=dict(
                os.environ,
                OPENBLAS_NUM_THREADS="1",
                OMP_NUM_THREADS="1",
                PYTHONHASHSEED=str(args.seed % 2**32),
            ),
        )
        if proc.returncode:
            report = dict(
                status="incomplete",
                open=1,
                remaining=[args.mode],
                reason=proc.stderr[-1600:] or f"worker exited {proc.returncode}",
            )
        else:
            report = json.loads(proc.stdout)
    except subprocess.TimeoutExpired:
        report = dict(status="incomplete", open=1, reason="time limit", remaining=[args.mode])
    report.update(config=config)
    publish(out / "report.json", (json.dumps(report, indent=2) + "\n").encode())
    print(args.profile, report["status"], report.get("q", ""), report.get("reason", ""))
    return int(report["status"] == "incomplete")


if __name__ == "__main__":
    if sys.argv[1:] == ["--worker"]:
        worker()
    else:
        sys.exit(main())
