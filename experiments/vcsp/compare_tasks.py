"""Reproduce the solver columns of tasks/LITERATURE.md from the public CLI."""

import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from synthesis.io import save
from vcsp.core import encoded, read, require
from vcsp.tasks import load

OUT = ROOT / "obj" / "task-comparison"
FIXTURES = {
    "binary": "vcsp/binary.json",
    "max-cut": "vcsp/triangle.json",
    "minones": "minones/coupled.cnf",
    "mixed": "vcsp/charged.json",
    "nae": "vcsp/nae.json",
    "signed": "signed/example.gates",
    "vertex-cover": "vcsp/triangle.json",
    "weighted": "priority/mixed-g5.wcnf",
    "weighted-minones": "vcsp/weighted-minones.json",
}


def run(*args, offline=True):
    flags = ["-E", "-S"] if offline else []
    output = subprocess.check_output(
        [sys.executable, *flags, *args], cwd=ROOT, text=True, env=dict(os.environ, OPENBLAS_NUM_THREADS="1")
    )
    return json.loads(output)


def policy(name, task, *options):
    path = OUT / (name + ".json")
    run("-m", "vcsp", "policy", task, *options, "--out", path, offline=False)
    report = run("verify_vcsp.py", path, "--task", task)
    require(report["status"] == "verified", f"unverified {name}")
    keys = ("backend", "status", "scope", "assumptions", "parameter", "q", "ratio")
    return path, {key: report[key] for key in keys if key in report}


def compare(name, fixture):
    task = ROOT / "tasks" / (name + ".json")
    sample = ROOT / "tests" / "fixtures" / fixture
    objective = load(read(task), sample, explicit=True)
    require(len(objective.variables) <= 18, "use a small fixture for exhaustive audit")
    optimum, _ = objective.optimum()
    entry = {"fixture": fixture, "optimum": encoded(optimum)}
    for mode, flags in [("default", ()), ("auto", ("--strategy", "auto"))]:
        path, report = policy(f"{name}-{mode}", task, *flags)
        answer = run("-m", "vcsp", "solve", path, sample, "--audit")
        require(objective.value(set(answer["true"])) == optimum, f"wrong solution for {name}")
        entry[mode] = dict(report, answer=answer)
    return entry


def main():
    results = {name: compare(name, fixture) for name, fixture in FIXTURES.items()}
    # --residual expects the bare profile, not a task wrapper.
    residual = OUT / "residual.json"
    save(residual, read(OUT / "weighted-default.json")["policy"])
    for ratio in (1, 3, 6):
        name = f"signed-r{ratio}"
        task = OUT / (name + "-task.json")
        save(task, dict(read(ROOT / "tasks/signed.json"), ratio=ratio))
        options = ("--residual", residual) if ratio > 1 else ()
        _, results[name] = policy(name, task, *options)
    save(OUT / "results.json", results)
    print(OUT / "results.json")


if __name__ == "__main__":
    main()
