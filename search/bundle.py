"""Package v3 runs for offline verification without a solver or search history."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

from synthesis.io import writer
from synthesis.language import ROOT, digest, read_json, require

# An explicit allow-list keeps the verifier separate from the generator.
SOURCES = {
    "": "verify_certificate_v3.py",
    "synthesis": "__init__.py language.py io.py",
    "priority": "__init__.py format.py",
    "profiles": "weighted_priority.json priority_lemmas.json",
    "verifier": "__init__.py check.py formula.py refine.py semantic.py",
    "verifier/v2": "__init__.py fold.py weighted_dispatch.py weighted_state.py tangent.py",
    "verifier/v3": ("__init__.py decision.py local.py symbolic.py triples.py finite.py finite_bound.py coupled.py "
                    "priority.py short.py incidence.py marked.py trials.py attainment.py"),
}
EXAMPLES = ("31 22 root root-matching triples triples-fit components one-leaf small finite-3 finite-all "
            "finite-3-inspect finite-3-two finite-3-opt no-inspection questions coupled priority-compatibility "
            "priority-free priority-short priority-incidence priority-marked").split()
QUICK = set("31 22 root triples-fit small no-inspection coupled priority-marked".split())
KEYS = ("profile", "status", "scope", "origin", "manual_fraction", "full_synthesis", "q", "fitted", "maximum",
        "nodes", "open", "tree_sha256", "config_sha256", "short_scenarios", "attained_constraints")


def instructions(experiments):
    lines = [
        "# Независимая проверка синтеза v3", "",
        "Распакуйте архив. Запускайте команды из этой папки в Linux с Python 3.10+.",
        "Проверяющему достаточно стандартной библиотеки Python.", "",
        "Для быстрой проверки выполните `python3 -E -S recheck.py`.",
        "Для проверки всех результатов и каталогов Priority выполните `python3 -E -S recheck.py --all`.", "",
        "Программа сверяет SHA-256 файлов, затем независимо пересчитывает статус,",
        "область вывода, цену и идентификаторы деревьев. Хеши позволяют обнаружить",
        "повреждение файлов. Они не удостоверяют происхождение самого архива.", "",
        "Статус `conditional` зависит от внешних лемм. Для `incomplete` остаются",
        "открытые условия. Такие отрицательные контроли имеют код выхода 1.",
        "Ошибку чтения или неверное доказательство программа отклоняет при любом ожидаемом статусе.", "",
        "| Каталог в examples | Статус | Область | q | Доля ручных узлов | Открыто |",
        "|---|---|---|---:|---:|---:|"]
    for path, entry in experiments.items():
        if path.startswith("examples/"):
            r = entry["expected"]
            lines.append(f'| {path[9:]} | {r["status"]} | {r["scope"]} | {r.get("fitted", r["q"])} '
                         f'| {r["manual_fraction"]} | {r["open"]} |')
    name, example = next(iter(experiments.items()))
    lines.extend(["", "Для подробного отчёта по одному примеру выполните", "", "```sh",
                  f'python3 -E -S verify_certificate_v3.py {name}/{example["stream"]} '
                  f'--config {name}/config.json --profile {example["expected"]["profile"]} '
                  '--summary --report details.json', "```", "",
                  "Нижние границы относятся только к указанным системам ограничений."])
    if any(n.startswith("ablation/") for n in experiments):
        lines.extend(["", "Для сравнения серий A–D откройте `ablation/index.html`.",
                      "Проверяющий воспроизводит цены и допустимость стратегий.",
                      "Полноту оптимизации проверяют отдельные тесты основного проекта."])
    return ("\n".join(lines)+"\n").encode()


def package(folder, only=None):
    """Use published certificates or explicitly incomplete negative controls."""
    experiments, files = {}, {}
    for directory, names in SOURCES.items():
        for name in names.split():
            path = Path(directory)/name
            files[str(path)] = (ROOT/path).read_bytes()
    files["recheck.py"] = (ROOT/"verifier/recheck.py").read_bytes()

    def add(source, path, quick=False):
        result = json.loads((source/"report.json").read_bytes())
        incomplete = result["status"] == "incomplete"
        require(result["status"] in ("conditional", "verified", "incomplete") and "error" not in result,
                f"invalid result for {path}")
        stream = "candidate.jsonl" if incomplete or path.startswith("ablation/") else "proof.jsonl"
        data = (source/stream).read_bytes()
        config = (source/"config.json").read_bytes()
        require(sha256(data).hexdigest() == result["candidate_sha256"] and
                digest(read_json(config)) == result["config_sha256"], f"stale run {path}")
        files[path+"/"+stream] = data
        files[path+"/config.json"] = config
        trials = not incomplete and result["domain"]["kind"] == "priority"
        if trials:
            ledger = read_json((source/"trial-manifest.json").read_bytes())
            require(ledger["complete"] and ledger["candidate_sha256"] == result["candidate_sha256"],
                    f"unfinished trial catalogue {path}")
            for name in ("effects.jsonl", "trial-cleanups.jsonl"):
                trace = (source/name).read_bytes()
                require(ledger["files"][name] == sha256(trace).hexdigest(), f"wrong ledger {path}/{name}")
                files[path+"/"+name] = trace
        experiments[path] = dict(stream=stream, quick=quick, trials=trials,
                                 expected={k: result[k] for k in KEYS if k in result})

    # The selection is a set. Keep the README and hence the archive stable
    # when the same experiments are given in a different command-line order.
    for name in EXAMPLES if only is None else sorted(set(only)):
        require(all(re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9_.-]*", part) for part in name.split("/")),
                "expected a relative experiment directory name")
        base = folder/"blind" if only is None and name in ("questions", "no-inspection") else folder
        add(base/name, "examples/"+name, only is not None or name in QUICK)
    require(experiments, "no experiments selected")
    if only is None:
        from visualizer.ablation import page
        base = folder/"ablation"
        files["ablation/report.json"] = (base/"report.json").read_bytes()
        report = read_json(files["ablation/report.json"])
        files["ablation/index.html"] = page(report).encode()
        require(len(report["series"]) == 21 and report["source_classes"] == 18, "incomplete ablation")
        for name, rows in sorted(report["classwise"].items()):
            add(base/name, "ablation/"+name)
            for record in rows.values():
                path = Path(record["candidate"]).parent
                add(base/path, "ablation/"+str(path))
    files["README.md"] = instructions(experiments)
    manifest = dict(experiments=experiments, files={path: sha256(data).hexdigest() for path, data in files.items()})
    files["manifest.json"] = (json.dumps(manifest, indent=2, sort_keys=True)+"\n").encode()

    # Fixed ZIP metadata, ordering and compression, with no machine-specific paths.
    dest = folder/("replay-v3.zip" if only is None else "replay-selection.zip")
    with writer(dest, binary=True) as output, ZipFile(output, "w") as archive:
        for path, data in sorted(files.items()):
            info = ZipInfo("replay-v3/"+path)
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=7)
    return dest, len(experiments)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT/"obj/synthesis", help="existing experiment directory")
    parser.add_argument("--only", nargs="+", help="package only these relative paths, e.g. 31 blind/questions")
    args = parser.parse_args()
    file, count = package(args.out, args.only)
    print(f"{file} ({count} experiments) sha256={sha256(file.read_bytes()).hexdigest()}")
