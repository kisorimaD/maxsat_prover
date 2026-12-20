"""Bind a complete strategy to a checked Boolean input language."""

from vcsp.core import fields, rational, require
from vcsp.tasks import POLICY, REFERENCE, backend, validate_task


def binding(doc, expected=None):
    """Check the wrapper only. Solver or replay checks the embedded policy."""

    fields(doc, "format", "task", "policy")
    require(doc["format"] == POLICY, "expected a task policy")
    task, policy = doc["task"], doc["policy"]
    if expected is not None:
        validate_task(expected)
        require(expected == task, "certificate describes a different task")
    if isinstance(policy, dict) and policy.get("format") == "vcsp-table-policy-1":
        validate_task(task)
        return "tables"
    executor = backend(task)
    if executor == REFERENCE:
        require(policy is None, "table reference does not take a profile policy")
    else:
        require(
            type(policy) is dict and policy.get("format") == "vcsp-policy-1",
            "expected an existing global policy",
        )
        require(
            rational(policy.get("ratio", 0)) <= rational(task.get("ratio", 0)),
            "policy requires a stronger weight restriction than the task",
        )
        require(policy.get("profile") == executor, "wrong executor for task")
    return executor


def replay(doc, expected=None):
    from .dispatch import verify

    executor = binding(doc, expected)
    task = doc["task"]
    if executor == "tables":
        from .table_policy import replay as check

        return check(task, doc["policy"])
    if executor == REFERENCE:
        report = {"status": "verified", "scope": "all-inputs", "parameter": "n", "q": "2", "assumptions": []}
    else:
        report = verify(doc["policy"], executor)
    return dict(report, task=task["name"], backend=executor)
