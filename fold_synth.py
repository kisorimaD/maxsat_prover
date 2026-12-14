"""Synthesize a v2 catalog of minimum two-variable blocks.

Adapted from weighted/fold_synth.py in weighted_maxsat_np. Each opaque
tail can occur at most once in the output (research-weighted-fold.md).
"""
import argparse
from functools import lru_cache
from itertools import combinations_with_replacement, product
import json
from pathlib import Path

SIGNS = list(product((-1, 0, 1), repeat=2))
POINTS = list(product((-1, 1), repeat=2))


def encode(row):
    return ''.join('-0+'[x + 1] for x in row)


def canonical(matrix):
    return min(tuple(sorted((s * row[i], t * row[1-i]) for row in matrix))
               for i in range(2) for s, t in POINTS)


def degrees(matrix):
    return tuple(sorted((sum(abs(a[i]) for a in matrix) for i in range(2)), reverse=True))


def classes(family):
    """Combine interchangeable slots only if they never occur together."""
    def alike(i, j):
        return all(not {i, j} <= a and (i not in a or (a - {i}) | {j} in family)
                   and (j not in a or (a - {j}) | {i} in family) for a in family)

    blocks = []
    for i in sorted(set().union(*family)):
        for group in blocks:
            if alike(i, group[0]):
                group.append(i)
                break
        else:
            blocks.append([i])
    return blocks


CUBES = {row: sum(1 << j for j, (s, t) in enumerate(POINTS) if row[0] != s and row[1] != t)
         for row in SIGNS}


@lru_cache(None)
def realizations(size, options):
    """Label each assignment by a contained minimum, requiring one exact
    witness per minimum. Keep the least prefix per ordered degree pair.
    """
    r = len(options)
    feasible = {}
    seen = set()
    for labels in product(range(r), repeat=4):
        if len(set(labels)) != r:
            continue
        masks = [sum(1 << i for i in range(4) if j in options[labels[i]]) for j in range(size)]
        for exact in product(*([i for i in range(4) if labels[i] == a] for a in range(r))):
            mask = sum(1 << i for i in exact)
            candidates = tuple(tuple(s for s, cube in CUBES.items()
                                     if cube & need == need and not mask & (cube ^ need))
                               for need in masks)
            if candidates in seen or not all(candidates):
                continue
            seen.add(candidates)
            states = {(0, 0): ()}
            for choices in candidates:
                after = {}
                for (d, e), rows in states.items():
                    for a, b in choices:
                        key = d + abs(a), e + abs(b)
                        value = rows + ((a, b),)
                        after[key] = min(after.get(key, value), value)
                states = after
            for key, rows in states.items():
                feasible[key] = min(feasible.get(key, rows), rows)
    return feasible


def synthesize(matrix):
    supports = {frozenset(i for i, row in enumerate(matrix) if row[0] != x and row[1] != y)
                for x, y in POINTS}
    family = {s for s in supports if not any(t < s for t in supports)}
    groups = classes(family)
    options = tuple(sorted({tuple(i for i, g in enumerate(groups) if not s.isdisjoint(g))
                            for s in family}))
    d, e = degrees(matrix)
    _, heads = min(((a > 0) + (b > 0), rows)
                   for (a, b), rows in realizations(len(groups), options).items()
                   if max(a, b) <= d and min(a, b) <= e)
    return dict(minimum=len(groups), groups=groups, heads=list(map(encode, heads)))


def catalog():
    rules = {}
    for n in range(3, 10):
        for matrix in combinations_with_replacement(SIGNS[:4] + SIGNS[5:], n):
            if not any(a * b for a, b in matrix):
                continue
            if any(not (-1 in col and 1 in col) for col in zip(*matrix)):
                continue
            a, b = degrees(matrix)
            if a <= 5 and b >= 3 and canonical(matrix) == matrix:
                rules[' '.join(map(encode, matrix))] = synthesize(matrix)
    return dict(format='weighted-fold-v2', objective='maximize-reward', rules=rules)


def cpp(rules):
    for key, rule in rules.items():
        if rule['minimum'] == len(key.split()):
            continue
        groups = ','.join('{"%s",{%s}}' % (head, ','.join(map(str, group)))
                          for head, group in zip(rule['heads'], rule['groups']))
        yield '{"%s",{%s}},\n' % (key, groups)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--cpp', type=Path)
    parser.add_argument('--two-tails', type=Path, help='concrete two-tail input instead of the catalog')
    args = parser.parse_args()
    if args.two_tails:
        if args.cpp:
            parser.error('--cpp is only for the two-variable catalog')
        from two_tail import synthesize as concrete_rule
        from verifier.check import unique_json_object
        from verifier.v2.fold import check_two_tail
        data = concrete_rule(json.loads(args.two_tails.read_text(), object_pairs_hook=unique_json_object))
        check_two_tail(data)
    else:
        data = catalog()
    args.out.write_text(json.dumps(data, sort_keys=True, indent=1) + '\n')
    if args.cpp:
        args.cpp.write_text(''.join(cpp(data['rules'])))
