"""Fresh build and blind discovery without a dispatcher, answer table or script."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
# This is an allow-list. A new compatibility file is never copied by default.
SOURCE = {
    "": "Makefile fold_synth.py verify_certificate_v3.py",
    "include": "block.h cert_json.h cnf.h cover_problem.h group_cover.h measure.h residual_search.h",
    "src": "block.cpp cert_json.cpp cnf.cpp group_cover.cpp measure.cpp reductions.cpp residual_search.cpp",
    "search": "__init__.py local_worker.cpp finite_worker.cpp synthesize.py coupled_model.py",
    "search/synthesis": "__init__.py core.py local.py symbolic.py triples.py finite.py finite_local.py coupled.py contacts.py failures.py",
    "synthesis": "__init__.py io.py language.py weighted.py triples.py finite.py solve.py replay.py",
    "verifier": "__init__.py formula.py semantic.py",
    "verifier/v2": "fold.py",
    "verifier/v3": "__init__.py decision.py local.py symbolic.py triples.py finite.py finite_bound.py coupled.py",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def run(work, results, out):
    manifest = {}
    for folder, files in SOURCE.items():
        (work/folder).mkdir(parents=True, exist_ok=True)
        for file in files.split():
            path = Path(folder)/file
            data = (ROOT/path).read_bytes()
            (work/path).write_bytes(data)
            manifest[str(path)] = sha256(data).hexdigest()
    (work/"verifier/v2/__init__.py").touch()
    env = dict(os.environ, PYTHONNOUSERSITE="1", PYTHONHASHSEED="0", PYTHONPATH="")
    subprocess.run(["make", "-j2", "obj/local-worker", "obj/finite-worker"], cwd=work, env=env, check=True)
    # The fold catalogue was synthesized from the block semantics in this
    # very build. Remove even its intermediate files before discovery.
    for p in (work/"obj").iterdir():
        if p.name not in ("local-worker", "finite-worker"):
            p.unlink()

    def launch(title, cfg, complete=True, refit=None):
        folder = results/title
        (work/"input.json").write_text(json.dumps(cfg))
        cmd = [sys.executable, "-S", "-m", "search.synthesize", "--config", "input.json", "--out", folder]
        if refit:
            cmd.extend(["--refit-from", results/refit/"proof.jsonl"])
        result = subprocess.run(cmd, env=env, cwd=work)
        (work/"input.json").unlink()
        if result.returncode != int(not complete):
            raise RuntimeError(f"unexpected result for {title}")
        report = json.loads((folder/"report.json").read_text())
        if complete != (report["open"] == 0) or report["origin"] != "synthesized" or report["manual"]:
            raise ValueError(f"incorrect status for {title}")
        return json.loads((folder/"candidate.jsonl").read_text().splitlines()[1])["tree"]

    def config(name):
        return json.loads((ROOT/"experiments"/(name+".json")).read_text())

    # No template or scenario (even a configuration for another trial)
    # lives in the working copy during root synthesis.
    root = config("weighted-root")
    policy = launch("root", root)
    receipt = json.loads((results/"root/report.json").read_text())
    require(receipt["status"] == "verified" and receipt["full_synthesis"] and not receipt["lemmas"],
            "root needs manual decisions or external lemmas")
    require(not root["terminals"] and not root["lemmas"], "unexpected blind root catalogue")
    require(all(r["threshold"] == "synthesized" for r in receipt["provenance"]["decisions"] if "test" in r),
            "fixed threshold in the blind root")
    root["predicates"].reverse()
    for family in root["predicates"]:
        family["values"].reverse()
    root["select"].reverse()
    root["inspect"].reverse()
    root["actions"].reverse()
    require(launch("permuted-root", root) == policy, "catalogue order changed the root")
    triples = config("weighted-triples")
    launch("triples", triples)
    fitted = launch("triples-fit", triples, refit="triples")
    receipt = json.loads((results/"triples-fit/report.json").read_text())
    require(receipt["status"] == "verified" and receipt["full_synthesis"] and not receipt["lemmas"]
            and receipt["provenance"]["coefficients"] == "searched" and "triple_interval" in receipt,
            "missing fitted root or independent separation")
    # Repeat from only the fitted numeric parameters. Neither run
    # gets the previous policy as an import or a partial decision tree.
    rerun = json.loads((results/"triples-fit/config.json").read_text())
    for key in ("predicates", "select", "actions", "inspect"):
        rerun[key].reverse()
    for family in rerun["predicates"]:
        family["values"].reverse()
    require(launch("permuted-triples", rerun) == fitted, "changed tree at frozen fitted coefficients")
    alternate = launch("root-matching", config("weighted-root-matching"))
    require(alternate != policy, "expected a different matching strategy")
    original = config("weighted-31")
    plan = launch("31", original)
    require(plan["op"] == "expose-neighbour" and len(plan["children"]) == 67, "incomplete (3,1) split")
    permuted = config("weighted-31")
    permuted["domain"]["order"] = [-1, 1, 1, 1]
    require(launch("permuted-31", permuted)["clause"] == 1, "wrong placement after permutation")
    original["limits"]["inspections"] = 0
    require(launch("no-inspection", original, False)["drops"] == [3, 1], "unexpected direct branch")
    launch("questions", config("weighted-questions"), False)
    limited = json.loads((results/"questions/report.json").read_text())
    require(limited["open"] == 1 and limited["obligations"][0]["reason"] == "expensive",
            "unexpected restricted language result")
    launch("22", config("weighted-22"))
    launch("bench", config("finite-3"))
    launch("small", config("finite-small"))
    launch("coupled", config("minones-coupled"))
    # Neither the Priority policy nor any of its lemmas, source or test
    # formulas is available to this isolated preference search.
    orders = subprocess.check_output([sys.executable, "-S", "-c",
        "from search.synthesis.contacts import hypotheses; import json; print(json.dumps(list(hypotheses())))"],
        cwd=work, env=env)
    require(len(json.loads(orders)) == 2 and sum(h["closed"] for h in json.loads(orders)) == 1,
            "blind contact order search failed")

    # Delete the entire search side before replaying or solving a WCNF.
    for folder in ("search", "obj", "src", "include"):
        shutil.rmtree(work/folder)
    (work/"fold_synth.py").unlink()
    for folder in sorted(results.iterdir()):
        cfg = json.loads((folder/"config.json").read_text())
        cmd = [sys.executable, "-S", "verify_certificate_v3.py", folder/"candidate.jsonl", "--summary",
               "--config", folder/"config.json", "--profile", cfg["profile"]]
        check = subprocess.run(cmd, env=env, cwd=work)
        require(check.returncode == int(folder.name in ("no-inspection", "questions")),
                f"isolated verification failed for {folder.name}")
    for variant in ("root", "triples-fit"):
        for name in ("five-0", "mixed-g5", "cubic-4-3"):
            cmd = [sys.executable, "-E", "-S", "-m", "synthesis.solve", results/variant/"proof.jsonl",
                   ROOT/"tests/fixtures/priority"/(name+".wcnf"), "--report", results/variant/(name+".json"),
                   "--trace", results/variant/(name+".jsonl")]
            subprocess.run(cmd, env=env, cwd=work, check=True)
    (results/"contacts.json").write_bytes(orders)
    (results/"sources.json").write_text(json.dumps(manifest, indent=2)+"\n")
    shutil.copytree(results, out, dirs_exist_ok=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT/"obj/synthesis/blind")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work, tempfile.TemporaryDirectory() as results:
        run(Path(work), Path(results), args.out)
