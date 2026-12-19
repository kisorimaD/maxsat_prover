"""Independent lower bounds for finite observation strategies.

The centre and site must be chosen uniformly. After the observation, give
an oracle the entire formula and even allow all proper two-bit products.
This relaxation gives a lower bound irrespective of the selected programs.
The number of observable children is counted before this relaxation.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

from synthesis.language import require
from verifier.semantic import group_images
from verifier.v2.fold import minimal, minimum_size


def full_information(rows, cfg, terms, incumbent=None):
    """Relax all information constraints for a single small instance.

    Every partial product extends to a product of the full row space by
    freeing the invisible variables. Its drop is unchanged. For dominance,
    extend the replacement row by the same assignment of the invisible bits.
    We may therefore give the solver every bit, any proper signed product,
    unlimited branching depth and the best pair, regardless of the path.
    """
    variables = sorted({abs(x) for c in rows for x in c})
    k = len(variables)
    require(k <= 3, "full-information lower bound is for tiny inputs")
    previous = Fraction(incumbent["price"]) if incumbent else Fraction(0)
    costs = []
    pairs = []
    if "fold" in cfg["actions"]:
        for pair in combinations(variables, 2):
            block = tuple(tuple((i if x in c else -i) for i, x in enumerate(pair, 1)
                                if x in c or -x in c) for c in rows if any(abs(x) in pair for x in c))
            _, family, possible = supports(block, True)
            pairs.append(dict(pair=pair, slots=len(block), required=minimum_size(family)))
            if possible:
                # Grant even an unproved fold the best conceivable outcome.
                # This relaxation cannot improve on an earlier witness if
                # its cheapest action already costs at most that bound.
                if terms[len(block)] <= previous:
                    return incumbent
                costs.append(terms[len(block)])
    omitted = []
    for r in range(1 << k):
        truths = {v if r >> j & 1 else -v for j, v in enumerate(variables)}
        omitted.append(frozenset(i for i, c in enumerate(rows) if truths.isdisjoint(c)))
    need = frozenset(minimal(set(omitted)))
    table = {frozenset(): (Fraction(0), [])}
    for dimension in range(k):
        for group in combinations(range(1 << k), 1 << dimension):
            try:
                group_images(variables, group)
            except ValueError:
                continue
            supports_in_group = [omitted[r] for r in group]
            gain = need.intersection(supports_in_group)
            # A clause disappears exactly when its truth value is constant
            # on this product. The calls are counted with multiplicity.
            drop = (len(rows)-len(frozenset.union(*supports_in_group))
                    + len(frozenset.intersection(*supports_in_group)))
            if not gain or not drop:
                continue
            for covered, (cost, chosen) in list(table.items()):
                after = covered | gain
                price = cost+terms[drop]
                if after not in table or price < table[after][0]:
                    table[after] = price, chosen+[dict(rows=group, drop=drop)]
    best, groups = table[need]
    if best <= previous:
        return incumbent
    return dict(scope="full information on one input", input=[[c, min(cfg["domain"]["weights"])] for c in rows],
                minimal_supports=sorted(sorted(s) for s in need), pairs=pairs, products=groups,
                product_price=str(best), price=str(min([best]+costs)))


@lru_cache(32768)
def supports(pattern, fold):
    """Positions not guaranteed true on each of the four rows."""
    omitted = tuple(frozenset(i for i, head in enumerate(pattern) if not any(
        bool(row & (1 << (abs(x)-1))) == (x > 0) for x in head)) for row in range(4))
    family = minimal(set(omitted))
    can_fold = fold and all(3 <= sum(v in c or -v in c for c in pattern) <= 5 for v in (1, 2))
    # Distinct nonempty cofactors require distinct output disjunctions.
    # If this test permits a fold, we give it the most optimistic price.
    can_fold = can_fold and minimum_size(family) < len(pattern)
    return omitted, family, can_fold


def product_bound(omitted, family, empty, terms):
    """Exact minimum on a single input by covering its minimal supports.

    A row with a minimal unsatisfied support can be replaced only by
    another row with exactly that support. All other rows are dominated.
    A proper signed product on two bits is a singleton or one of six
    pairs. A position disappears if all its rows satisfy the head or
    none do and its remaining tail is empty.
    """
    table = {frozenset(): Fraction(0)}
    for size in (1, 2):
        for group in combinations(omitted, size):
            gain = family.intersection(group)
            if not gain:
                continue
            drop = len(empty)-len(frozenset.union(*group)) + sum(
                empty[i] for i in frozenset.intersection(*group))
            if not drop:
                continue
            for prior, cost in list(table.items()):
                after = prior | gain
                price = cost+terms[drop]
                if after not in table or price < table[after]:
                    table[after] = price
    return table[frozenset(family)]


class OneExposure:
    def __init__(self, cfg, terms):
        self.terms = terms
        self.fold = "fold" in cfg["actions"]
        self.weight = min(cfg["domain"]["weights"])
        self.centre = {by: {} for by in cfg["select"]}
        self.shortest = {}

    def update(self, signature, rows):
        for by, trials in self.centre.items():
            index = 0 if by == "first" else max(range(len(signature)), key=lambda j: sum(signature[j][:2]))
            p, n, up, un, *_ = signature[index]
            x = (index+1)*(1 if p >= n else -1)
            direct = self.terms[p+un]+self.terms[n+up]
            if by not in self.shortest or p+n < self.shortest[by][0]:
                self.shortest[by] = p+n, x, rows
            # The shortest centre forbids every larger site. Without an
            # exposed neighbour, even a tail test leaves a single bit.
            stop = trials.setdefault(-1, {})
            if direct > stop.get("price", 0):
                stop.update(price=direct, pivot=x, sample=rows)
            slots = (c for c in rows if x in c or -x in c)
            for site, body in zip(range(self.shortest[by][0]), slots):
                entry = trials.setdefault(site, {})
                y = next((v for v in body if abs(v) != abs(x)), None)
                if y is None:
                    pattern, calls = (), 2
                else:
                    block = [c for c in rows if x in c or -x in c or y in c or -y in c]
                    pattern = tuple(tuple(i if v in c else -i for i, v in ((1, x), (2, y))
                                          if v in c or -v in c) for c in block)
                    omitted, family, can_fold = supports(pattern, self.fold)
                    # A product covers at most two distinct minimal
                    # supports. A legal fold always has one residual call.
                    calls = 1 if can_fold or len(family) <= 2 else 2
                choices = entry.setdefault("choices", {})
                choices[pattern] = calls
                if direct <= entry.get("price", 0):
                    continue
                if not pattern:
                    price = direct
                elif can_fold:
                    price = self.terms[len(pattern)]
                else:
                    empty = tuple(len(c) == len(h) for c, h in zip(block, pattern))
                    price = product_bound(omitted, family, empty, self.terms)
                if price > entry.get("price", 0):
                    entry.update(price=price, pivot=x, neighbour=y, sample=rows)

    def finish(self, maximum, nodes):
        def weighted(rows):
            return [[c, self.weight] for c in rows]

        selectors, alternatives = [], []
        for by, trials in self.centre.items():
            count, x, sample = self.shortest[by]
            selectors.append(dict(by=by, sites=count, pivot=x, input=weighted(sample)))
            for site in range(-1, count):
                row = trials[site]
                choices = row.get("choices", {})
                size = 4 if site == -1 else 2+len(choices)+sum(choices.values())
                alternatives.append(dict(by=by, site=site if site >= 0 else None,
                    action="expose-neighbour" if site >= 0 else "no exposure", outcomes=len(choices),
                    price=str(row["price"]), minimum_nodes=size, pivot=row["pivot"],
                    neighbour=row.get("neighbour"), input=weighted(row["sample"])))
        price, size = min((Fraction(a["price"]), a["minimum_nodes"]) for a in alternatives)
        require((price, size) <= (maximum, nodes), "one-exposure lower bound exceeds the candidate")
        return dict(scope="one inspection without global questions", selectors=selectors,
                    alternatives=alternatives, price=str(price), minimum_nodes_at_bound=size,
                    tight=price == maximum, price_and_size_optimal=(price, size) == (maximum, nodes))
