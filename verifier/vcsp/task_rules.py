"""Check the entire matrix of source actions and target functions."""

import json
from collections import Counter

from vcsp.core import fields, require
from vcsp.task_rules import LIBRARY, TRANSFER, actions, guard, target_rule
from vcsp.tasks import validate_task


def same(actual, expected, message):
    # Python equality conflates booleans and integers.
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def replay(doc, expected=None):
    task = doc["task"]
    validate_task(task)
    if expected is not None:
        same(task, expected, "different task")
    counts = Counter()
    if doc["format"] == LIBRARY:
        fields(doc, "format", "task", "entries")
        entries = doc["entries"]
        require(type(entries) is list, "expected rules")
        domain = [(k, a) for k, s in sorted(task["functions"].items()) for a in actions(s)]
        require(len(entries) == len(domain), "incomplete action library")
        for entry, (name, action) in zip(entries, domain):
            proof = guard(task["functions"][name], action)
            same(entry, {"function": name, "action": action, "guard": proof}, "incorrect local rule or guard")
            counts[proof["scope"]] += 1
    else:
        fields(doc, "format", "task", "source", "results")
        source, results = doc["source"], doc["results"]
        require(doc["format"] == TRANSFER and source["format"] == LIBRARY, "invalid transfer")
        replay(source)
        targets = sorted(task["functions"].items())
        require(
            type(results) is list and len(results) == len(targets) * len(source["entries"]),
            "missing transfers",
        )
        for j, result in enumerate(results):
            i, t = divmod(j, len(targets))
            entry = source["entries"][i]
            spec = source["task"]["functions"][entry["function"]]
            name, target = targets[t]
            proof = target_rule(spec, target, entry["action"])
            same(result, {"entry": i, "function": name, "guard": proof}, "incorrect transfer or scope")
            counts[proof["scope"]] += 1
    return {"status": "verified", "scope": "local-rules", "task": task["name"], "scopes": dict(counts)}
