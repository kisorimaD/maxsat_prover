"""Search multiplicity preferences before generating concrete counterexamples."""
from itertools import combinations, permutations


def incidence(shared):
    """Derive other contact counts, independent of the order being tried.

    In a clean mixed component the degrees are 3 and 4 and all pairs
    use at least five positions. If fewer than two slots of the triple
    survive the positive assignment, its remaining slot vanishes as
    well. At least one shared position has a third literal, since two
    binary slots would create duplicate/opposite units on the right.
    """
    triple, maximum = 3, 4
    remaining = triple-shared
    if remaining >= 2:
        return []
    # The third variable survives and loses ALL positions shared with
    # the triple. Its degree after this loss is still at least three.
    return [[d, lost] for d in range(triple, maximum+1)
            for lost in range(1, shared+1) if d-lost >= triple]


def hypotheses():
    # The resolution row of the exact (5,1) analysis needs two remaining
    # occurrences of the processed triple. No preferred permutation is given.
    labels = tuple(range(1, 4+3-5+1))
    for order in permutations(labels):
        trials = []
        for n in range(1, len(labels)+1):
            for present in combinations(labels, n):
                choice = next(c for c in order if c in present)
                forced = incidence(choice)
                possible = not forced or any(lost in present for _, lost in forced)
                trials.append(dict(present=list(present), selected=choice, exact_51=possible,
                                   other_contacts=forced, remaining=3-choice,
                                   valid=not possible or 3-choice >= 2))
        yield dict(order=list(order), implications=trials, closed=all(t["valid"] for t in trials))
