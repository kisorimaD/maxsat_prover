"""Non-searching verification entry point. The format is never a proof status."""

from vcsp.core import require
from verifier.v2.fold import check_catalog


def verify(doc, expected=None, *, task=None):
    kind = doc["format"]
    if task is not None:
        require(
            kind in ("vcsp-task-policy-1", "vcsp-task-chain-1", "vcsp-task-rules-1", "vcsp-task-transfer-1"),
            "expected a task artifact",
        )
    if kind == "vcsp-task-policy-1":
        from .task import replay

        report = replay(doc, task)
    elif kind in ("vcsp-task-rules-1", "vcsp-task-transfer-1"):
        from .task_rules import replay

        report = replay(doc, task)
    elif kind == "vcsp-task-chain-1":
        from .task_chain import replay

        report = replay(doc, task)
    elif kind == "vcsp-comparison-1":
        from .comparison import replay

        report = replay(doc)
    elif kind == "vcsp-policy-1":
        if doc["profile"] == "weighted":
            from .bounds import replay_weighted

            report = replay_weighted(doc)
        else:
            from .other import replay

            report = replay(doc)
    elif kind == "vcsp-patches-1":
        from .steps import replay

        report = replay(doc)
    elif kind == "vcsp-transition-1":
        from .local import verify as check

        report = check(doc)
    elif kind == "vcsp-refutation-1":
        from .refute import replay

        report = replay(doc)
    elif kind == "vcsp-library-1":
        from .library import library

        report = library(doc)
    elif kind == "vcsp-composition-1":
        from .library import replay

        report = replay(doc)
    elif kind == "weighted-fold-v2":
        n, reductions = check_catalog(doc)
        report = {"status": "verified", "scope": "pair-catalog", "classes": n, "reductions": reductions}
    elif kind == "vcsp-transfer-1":
        from .transfer import replay

        report = replay(doc)
    elif kind == "vcsp-obstruction-1":
        from .witness import replay

        report = replay(doc)
    elif kind == "vcsp-transport-1":
        from .transport import replay

        report = replay(doc)
    elif kind == "vcsp-impact-1":
        from .impact import replay

        report = replay(doc)
    elif kind == "vcsp-tangents-1":
        from .tangents import replay

        report = replay(doc)
    elif kind == "vcsp-attainment-1":
        from .attain import replay

        report = replay(doc)
    elif kind == "vcsp-window-1":
        from .windows import replay

        report = replay(doc)
    elif kind == "vcsp-boundary-1":
        from .boundary import replay

        report = replay(doc)
    elif kind == "vcsp-interfaces-1":
        from .interfaces import replay

        report = replay(doc)
    elif kind == "vcsp-window-family-1":
        from .frontier import replay

        report = replay(doc)
    else:
        raise ValueError(f"unknown format {kind!r}")
    if expected is not None:
        require(report.get("profile") == expected and kind == "vcsp-policy-1", "expected a global policy")
    return report
