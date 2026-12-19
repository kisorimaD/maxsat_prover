"""Reproducible, process-isolated search, proof replay and execution."""

import json
import os
import platform
import subprocess
import sys
import time
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

from synthesis.io import peak_kib, save

from .core import PROFILES, load_instance, read, require

ROOT = Path(__file__).resolve().parents[1]
PLAN = ROOT / "experiments/vcsp/plan.json"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def generate(options, out):
    name = options["name"]
    path = out / (name + ".json")
    report = {}
    if name.startswith("local-"):
        from .library import bundle, entry
        from .session import run_local

        config = read(ROOT / options["config"])
        if "max_pins" in options:
            config["grammar"]["max_pins"] = options["max_pins"]
        report = run_local(config)
        rule = report.pop("rule")
        doc = bundle([entry(name, rule, config["grammar"]["outside"], origin="synthesized")])
    elif name.startswith(("signed", "minones")):
        from .other import minones_policy, signed_policy

        doc = (
            minones_policy(single=options.get("single", False), depth=options.get("depth"))
            if name.startswith("minones")
            else signed_policy(
                options.get("ratio", 0),
                simple=options.get("simple", False),
                residual=read(out / "adjacent.json") if options.get("reuse") else None,
            )
        )
    elif name == "frontier":
        from .frontier import frontier

        doc = frontier()
        report = dict(bounds=doc["bounds"], tests=doc["tests"])
    elif name == "transfer":
        from .transfer import summary, transfer

        doc = transfer(read(out / "weighted.json")["pairs"])
        report = summary(doc["cases"])
    elif name == "obstruction":
        from .controls import obstruction

        doc = obstruction(read(out / "weighted.json"))
    elif name == "lower":
        from .optimize import lower

        doc = lower(read(out / "adjacent.json"))
    elif name == "attained":
        from .attain import certificate

        inputs = [load_instance("weighted", ROOT / file) for file in options["inputs"]]
        doc = certificate(read(out / "lower.json"), inputs, minimize=True, report=report)
    elif name == "mined":
        from .mine import mine

        doc, report = mine(read(out / "attained.json"), depth=options["depth"], limit=options["limit"])
    elif name.startswith("branches-"):
        from .tune import tune

        doc, report = tune(read(ROOT / options["config"]), depth=options["depth"], limit=options["limit"])
    elif name in ("dirty", "mined-dirty"):
        from .library import compose

        rule = read(out / options["library"])
        f = load_instance("weighted", ROOT / options["input"])
        doc, report = compose(f, rule, rule["point"], depth=1, force=True)
    else:
        from .controls import summarize_tree
        from .policy import weighted

        args = {k: v for k, v in options.items() if k not in ("name", "long", "fixed")}
        if "window_indices" in args:
            from .windows import parse_constraints

            guards = read(ROOT / "experiments/vcsp/windows.json")
            args["windows"] = parse_constraints([guards[i] for i in args.pop("window_indices")])
        if options.get("fixed"):
            args["tree"] = read(out / (options["fixed"] + ".json"))["tree"]
        history = []
        doc = weighted(**args, history=history)
        report = dict(history=history, effects=summarize_tree(doc))
    save(path, doc)
    return dict(sha256=digest(path), output=path.name, **report)


def replay(path):
    from verifier.vcsp.dispatch import verify

    doc = read(path)
    report = verify(doc)
    require(report["status"] == "verified", "incomplete search")
    broken = deepcopy(doc)
    if doc["format"] == "vcsp-policy-1":
        if doc["profile"] == "weighted":
            broken["tree"]["phases"][-1]["tests"].pop()
        else:
            broken["cases"][-1]["actions"].pop()
    elif doc["format"] == "vcsp-library-1":
        broken["entries"][0]["rule"]["actions"].pop()
    elif doc["format"] == "vcsp-obstruction-1":
        broken["effects"][0]["m"] += 1
    elif doc["format"] == "vcsp-tangents-1":
        broken["cuts"].pop()
    elif doc["format"] == "vcsp-attainment-1":
        broken["samples"][0]["effects"][0][0] += 1
    elif doc["format"] == "vcsp-impact-1":
        paths = broken["library"]["entries"][-1]["derivation"]
        if paths:
            paths[0].pop(0)
        else:
            broken["steps"][0]["arms"][0]["claim"]["m"] -= 1
    elif doc["format"] == "vcsp-composition-1":
        broken["tree"]["children"].pop()
    elif doc["format"] == "vcsp-transfer-1":
        broken["cases"].pop()
    elif doc["format"] == "vcsp-window-family-1":
        broken["routes"].pop()
    else:
        raise ValueError("unhandled negative control")
    try:
        verify(broken)
    except ValueError as exc:
        report["negative_control"] = str(exc)
    else:
        raise ValueError("negative control passed")
    return report


def execute(options, out):
    from .runtime import Solver

    p = read(out / (options["name"] + ".json"))
    f = load_instance(p["profile"], ROOT / options["input"])
    library = [read(out / (options["use"] + ".json"))] if "use" in options else []
    trace = []
    t = time.monotonic()
    solver = Solver(p, library=library, audit=True, trace=trace)
    started = time.monotonic()
    prefix = read(out / options["prefix"]) if "prefix" in options else None
    result = solver.solve(f, prefix=prefix)
    elapsed = time.monotonic() - started
    optimum, _ = f.optimum()
    require(result and f.value(set(result["true"])) == optimum, "different objective in exhaustive control")
    return dict(
        prepare_seconds=started - t,
        solve_seconds=elapsed,
        answer=result,
        stats=solver.stats,
        input=options["input"],
        sha256=digest(ROOT / options["input"]),
        trace=trace,
    )


def work(task, out, options):
    started = time.monotonic()
    if task == "generate":
        report = generate(options, out)
    elif task == "verify":
        report = replay(out / (options["name"] + ".json"))
    elif task == "solve":
        report = execute(options, out)
    else:
        raise ValueError("unknown job")
    return dict(seconds=round(time.monotonic() - started, 6), peak_kib=peak_kib(), **report)


def isolated(task, out, options, seed):
    command = [sys.executable] + (["-S"] if task != "generate" else [])
    command.extend(["-m", "vcsp.experiments", task, str(out), json.dumps(options)])
    env = dict(
        os.environ,
        PYTHONPATH="",
        PYTHONHASHSEED=str(seed),
        OPENBLAS_NUM_THREADS="1",
        OMP_NUM_THREADS="1",
        MKL_NUM_THREADS="1",
    )
    child = subprocess.run(command, cwd=ROOT, env=env, text=True, capture_output=True)
    require(child.returncode == 0, f"{options['name']} {task} failed\n{child.stderr}")
    return json.loads(child.stdout)


def run(directory, long=False):
    from .controls import orders

    plan = read(PLAN)
    require(plan["format"] == "vcsp-experiment-1", "unknown experiment plan")
    out = Path(directory).resolve()
    out.mkdir(parents=True, exist_ok=True)
    jobs = [o for o in plan["search"] if long or not o.get("long")]
    jobs += [
        dict(name="frontier"),
        dict(name="obstruction"),
        dict(name="lower"),
        dict(name="attained", inputs=plan["witnesses"]),
        dict(name="signed"),
        dict(name="signed-3", ratio=3, reuse=True),
        dict(name="signed-subsets", ratio=3, simple=True),
        dict(name="signed-6", ratio=6, reuse=True),
        dict(name="minones"),
        dict(name="minones-single", single=True),
        dict(name="minones-first", depth=0),
    ]
    jobs += [dict(name="local-" + p, config=plan["locals"][p]) for p in PROFILES]
    jobs.append(dict(name="local-two", config=plan["locals"]["minones"], max_pins=2))
    if long:
        jobs.append(dict(name="transfer"))
        cfg = plan["refinement"]
        jobs.extend(
            dict(name=f"branches-{d}", config=cfg["config"], limit=cfg["limit"], depth=d) for d in range(3)
        )
        jobs.append(dict(name="dirty", input=cfg["input"], library="branches-2.json"))
        jobs.append(dict(name="mined", depth=2, limit=cfg["limit"]))
        jobs.append(dict(name="mined-dirty", input=cfg["input"], library="mined.json"))
        jobs.extend(dict(name=f"signed-{r}", ratio=r, reuse=r > 1) for r in (1, 2, 4, 5, 20))
        jobs.append(dict(name="signed-fraction", ratio="1/4"))
        jobs.extend(dict(name=f"minones-level-{d}", depth=d) for d in range(1, 7))
    sources = [
        *ROOT.glob("vcsp/*.py"),
        *ROOT.glob("verifier/vcsp/*.py"),
        ROOT / "verifier/v2/fold.py",
        PLAN,
        ROOT / "experiments/vcsp/windows.json",
        ROOT / "vcsp/cover_worker.cpp",
        ROOT / "include/cover_problem.h",
    ]
    sources.extend(ROOT / p for p in plan["locals"].values())
    sources.extend(ROOT / p for p in plan["witnesses"])
    sources.extend(ROOT / plan["refinement"][k] for k in ("input", "config"))
    from importlib.metadata import version

    five, vectors = orders()
    log = dict(
        format="vcsp-experiment-report-1",
        python=platform.python_version(),
        scipy=version("scipy"),
        seed=plan["seed"],
        long=long,
        five_control=five,
        comparisons=vectors,
        sources={str(p.relative_to(ROOT)): digest(p) for p in sources},
        trials={},
        numerical_search=dict(
            grid=10**12,
            small=dict(method="Nelder-Mead", maxiter=500),
            extended=dict(
                method="SLSQP",
                starts=[1.32, 1.35, 1.4],
                cuts=32,
                trees=10,
                maxiter=300,
                terminal_diagonals=[3, 16],
                final_refit=True,
            ),
        ),
        unsupported=[
            dict(feature=key, missing=missing)
            for key, missing in (
                ("pair4", "destruction and birth of overlapping matches"),
                ("marked5", "joint propagation beyond the order control"),
                ("high34", "disabling the feature across the degree threshold"),
                ("marks", "persistence of disjoint hard obligations under arbitrary calls"),
            )
        ],
    )
    for opts in jobs:
        name = opts["name"]
        data = dict(options=opts)
        for task in ("generate", "verify"):
            data[task] = isolated(task, out, opts, plan["seed"])
        if name in ("dirty", "mined-dirty"):
            bind = dict(name="adjacent", input=opts["input"], prefix=name + ".json")
            data["solve"] = isolated("solve", out, bind, plan["seed"])
        if "q" in data["verify"]:
            profile = data["verify"]["profile"]
            data["q"] = float(Fraction(data["verify"]["q"]))
            bind = dict(name=name, input=plan["fixtures"][profile])
            if profile == "signed" and opts.get("name") != "signed":
                bind["input"] = plan["linked"]
            data["solve"] = isolated("solve", out, bind, plan["seed"])
            if profile == "minones":
                data["conflicts"] = isolated(
                    "solve", out, dict(name=name, input=plan["conflicts"]), plan["seed"]
                )
        log["trials"][name] = data
        save(out / "report.json", log)
    for p in PROFILES:
        log["trials"]["local-" + p]["solve"] = isolated(
            "solve",
            out,
            dict(
                name=("minones-single" if p == "minones" else p), input=plan["fixtures"][p], use="local-" + p
            ),
            plan["seed"],
        )
    best = min(
        (Fraction(v["verify"]["q"]), key)
        for key, v in log["trials"].items()
        if v["verify"].get("profile") == "weighted" and "q" in v["verify"]
    )
    log["best_weighted"] = dict(q=str(best[0]), file=best[1] + ".json")
    save(out / "report.json", log)
    return dict(
        report=str(out / "report.json"),
        q={k: v["q"] for k, v in log["trials"].items() if "q" in v},
        negative_controls=len(jobs),
        order=five["order"],
    )


if __name__ == "__main__":
    _, name, directory, data = sys.argv
    print(json.dumps(work(name, Path(directory), json.loads(data))))
