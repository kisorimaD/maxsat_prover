"""Finite unfolding of the concrete priority dispatcher, up to terminal calls."""
from collections import deque
from pathlib import Path

from priority.solve import Solver, features, parse_wcnf
from verifier.v2.weighted_state import replay

FIXTURES = Path(__file__).resolve().parents[1] / "tests/fixtures/priority"


class RecordingSolver(Solver):
    def clean(self, rows, first=()):
        paid, formula = super().clean(rows, first)
        replay(rows, self.last)
        self.cleanups.append(dict(before=rows, steps=self.last["trace"]))
        return paid, formula


def execution(text, limit=255):
    """Expand breadth-first. Never prune just one side of a branch."""
    source = parse_wcnf(text)
    if not source:
        raise ValueError("Ожидается WCNF с положительными весами")
    if len(source) > 256 or sum(len(c) for c, _ in source) > 4096:
        raise ValueError("Для дерева поддерживается до 256 клауз и 4096 вхождений")
    with RecordingSolver() as solver:
        solver.cleanups = []
        paid, root = solver.clean(source)
        nodes = []

        def append(formula, penalty, cleanup, assignment):
            item = dict(formula=formula, features=features(formula), penalty=penalty,
                        cleanup=cleanup, assignment=assignment, children=[])
            nodes.append(item)
            return len(nodes)-1

        todo = deque([append(root, paid, solver.cleanups[0], [])])
        while todo:
            item = nodes[todo.popleft()]
            solver.cleanups = []
            name, children = solver.step(item["formula"], observation=item)
            item["rule"] = name
            if len(nodes) + len(children) > limit:
                item["truncated"] = True
                continue
            assignments = item.pop("assignments", [[] for _ in children])
            cleanups = [None] * len(children) if name == "split" else solver.cleanups
            for (penalty, formula), cleanup, assignment in zip(children, cleanups, assignments, strict=True):
                index = append(formula, penalty, cleanup, assignment)
                item["children"].append(index)
                todo.append(index)
    return nodes


def examples():
    return [dict(name=name, nodes=execution((FIXTURES / name).read_text()))
            for name in ("mixed-g5.wcnf", "five-0.wcnf", "cubic-4-3.wcnf")]
