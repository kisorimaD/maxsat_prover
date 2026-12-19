# Stage 5 experiments

The [v3 synthesis guide](SYNTHESIS.md) covers stages 6–10, including
predicate selection, local proofs, the finite benchmark and joint fitting.
The [degree-three experiment](TRIPLES.md) fits a measure without external
lemmas and independently checks the resulting tree at 1.365676519989626.
The commands below reproduce the v2 control experiments.

Run from the repository root with the usual build dependencies, NetworkX,
NumPy and SciPy. The optimization, component and signed algorithms adapt the
research prototypes identified in the [roadmap](../docs/research/research-prover-roadmap.md#s5).
They run without a checkout of those prototypes.

```sh
make check-search
python3 -m search.driver --profile weighted-priority-v2 --mode fit-measure --seed 0 --out obj/search/weighted
python3 -m search.driver --profile minones-v2 --depth 2 --out obj/search/shallow
python3 -m search.driver --profile signed-conditions-v2 --tau 7/2 --out obj/search/ratio
```

The shallow run intentionally returns 1. Each directory holds the input hashes,
language, enumeration order and budgets in `config.json`, decisions in
`history.json` and the outcome in `report.json`. Replay of `proof.jsonl` uses
only the registered profile, checker and certificate. A new run rechecks the
incumbent before replacing it. Use a separate directory for each ratio.
A timeout or worker failure can leave only the last saved history and proof.
An incomplete report names the experiment still pending.

The default worker limits are 240 seconds and 4096 MiB of address space
(`--seconds`, `--memory-mib`). The template budget (`--templates`, default 1000)
must admit the entire profile. Depth (default 8) limits ring length and
the number of pins considered for the coupled rule. The other two profiles
use fixed finite catalogs. The order is deterministic for the recorded seed.

## Weighted

Hiding the coefficients gives the same interval as the research
`weighted/measure_search.py` reference, with a working target of 1.30275
in `working.jsonl`. The fitted proof establishes
`1.302747233496477 < q* <= 1.302747233496478` **for the fixed constraint system**.
The search separates expensive rows, refines the active equations and rounds
the point. Replay checks all constraints and a rational tangent bound.
The positive multipliers cancel all five auxiliary coordinates and give
slope −1 in log q. The lower endpoint gives a strict contradiction.
The three supporting effects occur on the five-0, mixed-g5 and cubic-4-3 fixtures.

After hiding the single-contact priority, preferring two contacts fails on
`priority-counterexample.wcnf`. The retained order requires the registered
singleton lemma. The history includes exact costs, trial centres, feature
values and the repeated five-0 transition through depth eight. At three
blocks, centres 1 and 12 give drops (5,1) and (5,20) with unit weights.
Renaming swaps these outcomes and changing weights can change cleanup.

The optional `python3 -m priority.solve --probe` tests both assignments
of each variable and retains the original split unless the measured cost
strictly decreases. Features lacking cleanup, initial-measure and induction
proofs are restricted to ranking. The [v3 short-clause experiment](SHORT_CLAUSES.md)
adds a seventh coordinate and a joint width split. Replaying all branches and
induction inequalities gives a conditional upper bound of `1.302687687283005`.
The [incidence refinement](INCIDENCE.md) tightens this to `1.302613725150943`
under the same structural assumptions. The [marked degree-five experiment](MARKED.md)
compares all six admissible orders of three classes of centres. Adding an
eighth coordinate gives a conditional upper bound of `1.299671708571617`.
All three experiments have separate rational lower bounds for their
respective systems of 682, 694 and 827 cases.
For the last system, [four unit-weight inputs](MARKED.md#attained) realize
the entire supporting plane. Replay checks that the chosen extension is
inapplicable independently of its price, verifies the order of cleanup
and recomputes the plane from the actual calls.

The [mixed eight-drop check](MARKED.md#mixed-tail)
includes the packing of seven triples on seven positions. The generator
and checker compare its price with the other forests at every coefficient
point. All 667 control prices and the fixed policy hash are preserved.

## Min-Ones

The search profile omits the manual coupled rule. With at most two pins
the optimum exceeds one. Three pins and an optional compatible pair recover
a five-branch cover costing 12914210503/13125517024 at the original 2.3776
target. The history includes masks and prices for rejected depths.

The separate component profile keeps restricted clauses after their triples
leave the work list. Replay checks 117,356 cover requirements, projection
costs, local intersection cases and the counter encoding. Regression tests
compare transitions on 113 connected subcubic graphs through seven vertices.
The extension to arbitrary components and the support argument depend on
the [component lemmas](../docs/research/research-minones-components.md).

The terminal encodes the restricted formula and cardinality counter on
O(k) variables for fixed support parameters. As in the
[derivation, §5.1](../docs/research/research-minones-derivation.md), assume
deterministic 3-SAT in subexponential time in the number of variables,
with polynomial input factors, arbitrary clause density and polynomial space.
Choose delta small and L large so that
`delta + log2(2.30799)/(L+1) < log2(2.308/2.30799)`.
The remaining slack absorbs the subexponential SAT and rounding factors.
Depth-first enumeration and sequential self-reduction reuse polynomial space.
The supplied DPLL is exponential and intended for small checks only.

```sh
python3 -m minones.components certificates/minones-components-sat-v2.jsonl tests/fixtures/minones/example.cnf 3
```

Add `--dimacs` to export the input with its budget counter.

## Signed OR/AND

Negating an AND introduces one negative disjunction and a constant shift.
Paying a penalty can underestimate the reward. Refusing it forces the
disjunction false, so one branch is exact at an optimum. For A ≤ B, at most
p penalties need be paid after conflict removal, since avoiding all penalties
loses at most pA. Weighting subsets by z = 1/φ gives the bound
`z^(-p) (1+z)^r = φ^(p+r)`. Replay checks φ exactly and 1.61804 separately.

At local base 1.4422, 17 of 20 common-minority templates close directly.
Exposing empty tails still leaves three families with graph cases.
For τ = B/A = 3 the global base is 1.51288. The checker verifies
`q^j >= j + q^(-τ)` for j = 1, 2, 3 with rational powers cleared,
then bounds larger neighbourhoods by induction. The skip budget,
protected groups and matching reduction rely on the
[frontier lemmas](../docs/research/research-signed-frontier.md).
Both new profiles list these dependencies in their conditional reports.

```sh
python3 -m signed certificates/signed-conditions-v2.jsonl tests/fixtures/signed/example.gates
```
