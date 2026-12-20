"""Search over finite, profile-independent Boolean strategies."""

from .task_rules import LIBRARY, TRANSFER, actions, guard, target_rule
from .tasks import validate_task


def library(task):
    validate_task(task)
    entries = [
        {"function": name, "action": a, "guard": guard(spec, a)}
        for name, spec in sorted(task["functions"].items())
        for a in actions(spec)
    ]
    return {"format": LIBRARY, "task": task, "entries": entries}


def transfer(source, task):
    from verifier.vcsp.task_rules import replay

    replay(source)
    validate_task(task)
    results = []
    for i, entry in enumerate(source["entries"]):
        spec = source["task"]["functions"][entry["function"]]
        for name, target in sorted(task["functions"].items()):
            results.append(
                {"entry": i, "function": name, "guard": target_rule(spec, target, entry["action"])}
            )
    return {"format": TRANSFER, "source": source, "task": task, "results": results}
