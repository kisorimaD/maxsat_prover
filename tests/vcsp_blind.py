"""Build from an allowlist, then compare in the parent checkout.

No solver, policy file, generated catalog, observation table, old measure or
search script is copied into the clean room. A second copy for replay also
has no new generator. No imported result can seed the search.
"""

import json
import shutil
import subprocess
import sys
import tempfile
from argparse import ArgumentParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from synthesis.io import publish, save
from vcsp.core import PROFILES, load_instance, read, require


def copy(path, target):
    dest = target / path
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(ROOT / path, dest)


def invoke(directory, *args, valid=True, packages=False):
    flags = ["-E", "-B"] + ([] if packages else ["-S"])
    child = subprocess.run([sys.executable, *flags, *args], cwd=directory, text=True, capture_output=True)
    require(child.returncode == (0 if valid else 1), f"{args}: {child.stdout[-250:]} {child.stderr}")
    return json.loads(child.stdout)


def compare(out, legacy):
    # This function first runs after the temporary directory is closed.
    import fold_synth
    from vcsp.measure import feature_vector
    from verifier.v2.fold import check_catalog
    from verifier.v3.marked import selection

    plan = read(ROOT / "experiments/vcsp/plan.json")
    data = read(out / "weighted.json")
    old = fold_synth.catalog()
    require(check_catalog(data["pairs"]) == (228, 99) and data["pairs"] == old, "catalog comparison failed")
    selection(read(out / "orders.json"))
    result = dict(pair_comparison="identical", degree_five="verified-by-v3")
    if (ROOT / "obj/vcsp-cover").is_file():
        from vcsp.other import minones_policy
        from vcsp.session import run_local

        require(read(out / "minones.json") == minones_policy(), "cover worker changed the Min-Ones policy")
        for profile in PROFILES:
            rules = read(out / ("local-" + profile + ".json"))
            direct = run_local(read(ROOT / plan["locals"][profile]))
            require(rules["entries"][0]["rule"] == direct["rule"], "cover worker changed a local rule")
        result["cover_worker"] = "identical"
    if not legacy:
        return result

    from minones.solve import Solver as MinOnes
    from priority.solve import Solver as Priority
    from priority.solve import features
    from signed.conditions import assignment, read_gates

    names = ["m", "low3", "high34", "low_has3", "low_units", "high_units"]
    for p in PROFILES:
        path = ROOT / plan["fixtures"][p]
        f = load_instance(p, path)
        current = read(out / (p + "-answer.json"))
        if p == "weighted":
            with Priority() as solver:
                penalty, witness = solver.assignment(f.native()[1])
            require(penalty == current["penalty"] == f.value(set(witness)), "Priority disagrees")
            result[p] = dict(penalty=penalty)
            # The six v2 coordinates are evaluated on both sides of
            # each concrete transition, even when only used for ranking.
            from vcsp.reduce import apply

            doc = read(out / "chain.json")
            from vcsp.core import Formula

            base = Formula.parse(doc["input"])
            states = [base, base.restrict(doc["pins"])]
            for move in doc["steps"]:
                states.append(apply(states[-1], move))
            for state in states:
                actual = feature_vector(state, names)
                require(tuple(actual[k] for k in names) == features(state.native()[1]), "feature mismatch")
            result[p]["vectors"] = len(states)
        elif p == "signed":
            reward, witness = assignment(read_gates(path))
            require(reward == current["reward"] == f.ceiling - f.value(witness), "Signed disagrees")
            result[p] = dict(reward=reward)
        else:
            solver = MinOnes(ROOT / "obj/minones/proof.jsonl")
            k = len(current["true"])
            formula = f.native()[1]
            witness = solver.solve(formula, k)
            require(
                solver.solve(formula, k - 1) is None and witness is not None and f.value(witness) == k,
                "Min-Ones disagrees",
            )
            result[p] = dict(minimum=k)
    return result


def blind(out, legacy=False):
    out.mkdir(parents=True, exist_ok=True)
    plan = read(ROOT / "experiments/vcsp/plan.json")
    shared = [
        "vcsp/__init__.py",
        "vcsp/core.py",
        "vcsp/pattern.py",
        "vcsp/embedding.py",
        "vcsp/measure.py",
        "verifier/__init__.py",
        "verifier/formula.py",
        "verifier/semantic.py",
        "verifier/v2/fold.py",
        "verify_vcsp.py",
    ]
    shared += [str(p.relative_to(ROOT)) for p in (ROOT / "verifier/vcsp").glob("*.py")]
    search = [
        "synthesis/__init__.py",
        "synthesis/io.py",
        "tests/fixtures/vcsp/chain.wcnf",
        "tests/fixtures/vcsp/pivots.wcnf",
        "tests/fixtures/vcsp/port4.wcnf",
        "experiments/vcsp/pivots.json",
        plan["linked"],
        plan["conflicts"],
        *plan["fixtures"].values(),
        *plan["locals"].values(),
    ]
    search += [str(p.relative_to(ROOT)) for p in (ROOT / "vcsp").glob("*.py") if p.name != "experiments.py"]
    log = dict(search=sorted(set(shared + search)), replay=sorted(shared), runs={})
    with tempfile.TemporaryDirectory() as work:
        area = Path(work)
        build, replay = area / "search", area / "replay"
        for root, files in ((build, shared + search), (replay, shared)):
            for path in files:
                copy(path, root)
            # The full package initializer also imports historical dispatchers.
            (root / "verifier/v2/__init__.py").touch()
        produced = []
        for p in PROFILES:
            policy = p + ".json"
            local = "local-" + p + ".json"
            process = log["runs"][p] = {}
            process["generation"] = invoke(build, "-m", "vcsp", "policy", p, "--out", policy, packages=True)
            process["local"] = invoke(build, "-m", "vcsp", "local", plan["locals"][p], "--out", local)
            for name in (policy, local):
                shutil.copyfile(build / name, replay / name)
                process[name] = invoke(replay, "verify_vcsp.py", name)
            negative = read(replay / policy)
            if p == "weighted":
                negative["tree"]["phases"][-1]["tests"].pop()
            else:
                negative["cases"][-1]["actions"].pop()
            save(replay / "broken.json", negative)
            process["negative"] = invoke(replay, "verify_vcsp.py", "broken.json", valid=False)
            require(process["negative"]["status"] == "incomplete", "invalid policy passed")
            # Remove one selected branch. Demand an actual native formula
            # satisfying the guards, then restore the branch in the claim.
            entry = read(build / local)["entries"][0]
            draft = dict(
                config=read(build / plan["locals"][p]),
                tests=entry["tests"],
                rule=entry["rule"],
                assumptions=[],
                reason="dropped arm",
            )
            arm = draft["rule"]["actions"].pop()
            save(build / "draft.json", dict(format="vcsp-library-1", entries=[], open=[draft]))
            bad = p + "-counterexample.json"
            invoke(build, "-m", "vcsp", "refute", "draft.json", "--out", bad)
            shutil.copyfile(build / bad, replay / bad)
            check = process["counterexample"] = invoke(replay, "verify_vcsp.py", bad)
            require(
                check["scope"] == "counterexample" and check["before"] != check["after"], "no counterexample"
            )
            restored = read(replay / bad)
            restored["rule"]["actions"].append(arm)
            save(replay / "restored.json", restored)
            process["restored"] = invoke(replay, "verify_vcsp.py", "restored.json", valid=False)
            produced.append(bad)
            answer = invoke(build, "-m", "vcsp", "solve", policy, plan["fixtures"][p], "--audit")
            save(build / (p + "-answer.json"), answer)
            produced += [policy, local, p + "-answer.json"]
        for r in (3, 6):
            name = f"signed-{r}.json"
            run = log["runs"][name] = {}
            run["generation"] = invoke(
                build,
                "-m",
                "vcsp",
                "policy",
                "signed",
                "--ratio",
                str(r),
                "--residual",
                "weighted.json",
                "--out",
                name,
            )
            shutil.copyfile(build / name, replay / name)
            run["replay"] = invoke(replay, "verify_vcsp.py", name)
            broken = read(replay / name)
            broken["residual"]["tree"]["phases"][-1]["tests"].pop()
            save(replay / "broken.json", broken)
            run["negative"] = invoke(replay, "verify_vcsp.py", "broken.json", valid=False)
            require(run["negative"]["status"] == "incomplete", "bad reused strategy accepted")
            run["solve"] = invoke(build, "-m", "vcsp", "solve", name, plan["linked"], "--audit")
            require(run["solve"]["reward"] == 210, "unexpected linked optimum")
            produced.append(name)
        log["runs"]["conflicts"] = invoke(
            build, "-m", "vcsp", "solve", "minones.json", plan["conflicts"], "--k", "3", "--audit"
        )
        orders = invoke(
            build, "-c", "from vcsp.controls import orders; import json; print(json.dumps(orders()[0]))"
        )
        save(build / "orders.json", orders)
        invoke(
            build,
            "-m",
            "vcsp",
            "reduce",
            "weighted",
            "tests/fixtures/vcsp/chain.wcnf",
            "--pin",
            "1",
            "--slots",
            "2",
            "--private",
            "1",
            "--out",
            "chain.json",
        )
        produced += ["orders.json", "chain.json"]
        # Derive the guards, then reuse their refusals without access
        # to a stored list of patterns or the searcher during replay.
        edge = log["runs"]["boundary"] = {}
        edge["derive"] = invoke(build, "-m", "vcsp", "frontier", "--out", "family.json")
        edge["use"] = invoke(
            build,
            "-m",
            "vcsp",
            "boundary",
            "family.json",
            "--roles",
            "3",
            "3",
            "--slots",
            "6",
            "8",
            "--profile",
            "weighted",
            "--instance",
            "tests/fixtures/vcsp/port4.wcnf",
            "--out",
            "boundary.json",
        )
        for name in ("family.json", "boundary.json"):
            shutil.copyfile(build / name, replay / name)
            edge[name] = invoke(replay, "verify_vcsp.py", name)
            produced.append(name)
        conclusion = edge["boundary.json"]
        require(conclusion["applies_to_sample"] and conclusion["lower"]["incidences"] == 3, "bad implication")
        damaged = read(replay / "boundary.json")
        damaged["lower"]["ports"] += 1
        save(replay / "broken.json", damaged)
        edge["negative"] = invoke(replay, "verify_vcsp.py", "broken.json", valid=False)
        require(edge["negative"]["status"] == "incomplete", "inflated boundary passed")
        # Only the incident slots, q and candidate literals were supplied.
        # Derive a feature and price, then replay both the implication and
        # one concrete application without the candidate generators.
        joint = log["runs"]["tune"] = {}
        joint["generation"] = invoke(
            build, "-m", "vcsp", "tune", "experiments/vcsp/pivots.json", "--out", "joint.json"
        )
        joint["application"] = invoke(
            build,
            "-m",
            "vcsp",
            "compose",
            "weighted",
            "tests/fixtures/vcsp/pivots.wcnf",
            "--library",
            "joint.json",
            "--depth",
            "1",
            "--out",
            "application.json",
        )
        for name in ("joint.json", "application.json"):
            shutil.copyfile(build / name, replay / name)
            joint[name] = invoke(replay, "verify_vcsp.py", name)
            require(joint[name]["status"] == "verified", "unverified structural count")
            produced.append(name)
        require(
            joint["joint.json"]["rules"]["cover"]["price"] == joint["application.json"]["price"] == "81/128",
            "unexpected joint price",
        )
        damage = read(replay / "joint.json")
        damage["steps"][0]["arms"][0]["packing"].clear()
        save(replay / "broken.json", damage)
        joint["negative"] = invoke(replay, "verify_vcsp.py", "broken.json", valid=False)
        # Only now supply the examples. They, like the comparison data,
        # are unavailable when choosing the tests and the prices.
        examples = log["post_search"] = dict(inputs=plan["witnesses"])
        flags = []
        for path in plan["witnesses"]:
            copy(path, build)
            flags.extend(("--witness", path))
        name = "attained.json"
        examples["build"] = invoke(build, "-m", "vcsp", "lower", "weighted.json", *flags, "--out", name)
        shutil.copyfile(build / name, replay / name)
        examples["replay"] = invoke(replay, "verify_vcsp.py", name)
        require(examples["replay"]["scope"] == "realized-root-effects", "missing simultaneous attainment")
        produced.append(name)
        # Build a new reusable library without a local configuration file.
        # The target formula enters only after the open identities are fixed.
        examples["mine"] = invoke(build, "-m", "vcsp", "mine", name, "--out", "mined.json")
        target = examples["target"] = plan["refinement"]["input"]
        copy(target, build)
        examples["apply"] = invoke(
            build,
            "-m",
            "vcsp",
            "compose",
            "weighted",
            target,
            "--library",
            "mined.json",
            "--depth",
            "1",
            "--out",
            "mined-chain.json",
        )
        for path in ("mined.json", "mined-chain.json"):
            shutil.copyfile(build / path, replay / path)
            examples[path] = invoke(replay, "verify_vcsp.py", path)
            produced.append(path)
        fresh = examples["mined-chain.json"]
        require(fresh["improves"] and fresh["leaves"] == 2, "no useful transfer to dirty tails")
        selected = read(build / "mined-chain.json")["tree"]["use"]
        require(
            examples["mined.json"]["rules"][selected]["price"] == fresh["price"], "transfer lost its bound"
        )
        examples["answer"] = invoke(
            build,
            "-m",
            "vcsp",
            "solve",
            "weighted.json",
            target,
            "--prefix",
            "mined-chain.json",
            "--audit",
        )
        require(examples["answer"]["penalty"] == 40, "wrong optimum after transfer")
        for name in produced:
            publish(out / name, (build / name).read_bytes())
    log["controls"] = compare(out, legacy)
    save(out / "report.json", log)
    print(json.dumps(log["controls"]))


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--out", type=Path, default=ROOT / "obj/vcsp/blind")
    parser.add_argument("--legacy", action="store_true", help="compare with compiled and v2 solvers")
    args = parser.parse_args()
    blind(args.out, args.legacy)
