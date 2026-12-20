# MaxSAT Prover

A strategy generator and independent verifier for **Weighted MaxSAT** with
arbitrary-width soft clauses and positive binary integer weights. `m` counts
clause instances, including duplicates. The repository checks the local
recurrences of branching algorithms. The priority profile also includes a
concrete solver for all-soft WCNF inputs. A separate profile synthesizes
local strategies for **Min-Ones 3-SAT**.

**Как работает Weighted MaxSAT** · [Интерактивное руководство](guide/index.html)
и [PDF для чтения и печати](output/pdf/weighted-maxsat.pdf). На примере
четырёх залов разобраны поиск оптимального плана, Weighted Priority,
построение стратегии и проверка оценки времени. Для интерактивной версии
откройте скачанный HTML-файл в браузере. Он работает без сети.

See the [development plan for stages 1–5](docs/research/research-prover-roadmap.md),
the [synthesis guide for stages 6–10](search/SYNTHESIS.md), the
[synthesis roadmap](docs/research/research-prover-synthesis-roadmap.md),
the [Boolean VCSP roadmap for stages 11–20](docs/research/research-prover-vcsp-roadmap.md) and the
[research notes and proofs](docs/research/README.md).

## Декларативные задачи

[Руководство](tasks/README.md) показывает, как описать новую булеву задачу
одним JSON-файлом, решить её и проверить оценку для всего языка.
Например, для NAE-3-SAT достаточно стандартной библиотеки Python.

```sh
python3 -E -S -m vcsp solve tasks/nae.json tests/fixtures/vcsp/nae.json
python3 -E -S -m vcsp policy tasks/nae.json --out obj/nae.json
python3 -E -S verify_vcsp.py obj/nae.json --task tasks/nae.json
```

[Этапы 21–26](tasks/ROADMAP.md) включают вывод и перенос локальных правил,
цепочки преобразований и [сертификаты оценок](tasks/STRATEGIES.md).

## Build and run

Requirements: a C++17 compiler, GNU Make 4.3 or later, Boost headers (Multiprecision, Rational and DynamicBitset), and
Python 3.10 or later. Python replay uses the standard library. Stage 5 numerical search also uses NumPy and SciPy.
Joint strategy and measure fitting uses the same numerical dependencies.
The concrete singleton terminal and its tests also require NetworkX.

```sh
make check        # C++ and Python tests
make certificate  # q = 1.3803, the full adaptive weighted profile
```

`make certificate` invokes the batch generator, assembles
`pre_certificate.jsonl` into `proof_tree.json`, then checks it independently.
It accepts 470 strategy leaves and two analytic branching vectors at
`q = 13803/10000 < √2`, without imported Xiao lemmas. With the polynomial
matching terminal this yields `O*(1.3803^m)` for the stated weighted model.
See [the bottleneck report](docs/bottleneck.md) for formulas and bounds.

## Boolean VCSP (stages 11–20)

The [VCSP guide](vcsp/README.md) covers local discovery, interactive
rules, iterative rewrites, structural queries and three executable
profiles. [Weighted analysis](vcsp/WEIGHTED.md) derives a policy at
**`O*(1.297386698494^m)`**. The checker rebuilds the incidence bounds
from the supported operations and path conditions. The search uses all
99 strict pair reductions and learns formulas with two opaque tails.
This policy imports no entries from the Priority lemma registry.
[A two-clause example](vcsp/README.md#transfer) runs the same rewrite
through all three semantics and produces the Min-Ones counterexample.
[Negative queries](vcsp/README.md#boundary) turn failed matches into
bounds on the number of external occurrences. [Two-position
projections](vcsp/OFFERS.md) simplify the remaining problem iteratively.
[Three concrete inputs](vcsp/WEIGHTED.md#attained) put the optimum
within `1e-12` of this base for the same decisions, four counters and
per-step inequalities. They enter only after synthesis.
[Learning from an execution](vcsp/BRANCHES.md) extracts the variables
of a trace, re-synthesizes conditional rewrites with independent weights
and tails, and applies the resulting rule to another input.
[Concrete counterexamples](vcsp/README.md#refute) show which optimum
a missing branch loses, with all applicability conditions checked again.
[Counting local configurations](vcsp/COUNTS.md) shows how the search
chooses a different pivot after deriving a feature from candidate outputs.
[Min-Ones analysis](vcsp/MINONES.md) explains how iterating local
covers yields `O*(2.732050807569^k)` without a SAT oracle.
[Signed analysis](vcsp/SIGNED.md) reuses the full Weighted certificate
and recovers `O*(1.512876396865^m)` at penalty ratio 3.

```sh
make vcsp
make vcsp-demo
make vcsp-mine  # includes vcsp-attained, uses given prices and the standard library
python3 -E -S -m vcsp explain obj/vcsp/mined.json --id trace-2
make vcsp-counterexamples  # independently reproduce cost failures in the transfer table
python3 -E -S verify_vcsp.py obj/vcsp/weighted.json --policy weighted
python3 -E -S verify_vcsp.py obj/vcsp/frontier.json
python3 -E -S verify_vcsp.py obj/vcsp/boundary.json
python3 -m vcsp tune experiments/vcsp/pivots.json --out obj/vcsp/tuned.json
python3 -E -S verify_vcsp.py obj/vcsp/tuned.json
python3 -m vcsp solve obj/vcsp/minones.json tests/fixtures/vcsp/chain.cnf \
    --prefix obj/vcsp/chain-minones.json --audit
python3 -m vcsp solve obj/vcsp/weighted.json tests/fixtures/priority/mixed-g5.wcnf --audit
python3 -m vcsp solve obj/vcsp/signed.json tests/fixtures/signed/example.gates --audit
python3 -m vcsp solve obj/vcsp/signed-3.json tests/fixtures/vcsp/linked.gates --audit
python3 -m vcsp solve obj/vcsp/minones.json tests/fixtures/minones/coupled.cnf --k 3 --audit
```

Use `make check-vcsp` for the short tests and `make check-vcsp-long`
for isolated synthesis, replay, ablations and exhaustive comparisons
on small generated instances. The scope of a local identity, a proof
about one instance and a global policy are reported separately.

## Strategy synthesis (v3)

The [experiment files](experiments/) specify allowed predicates, selectors,
inspections, actions and limits. The v3 reader checks a chosen tree from
its input domain and the facts established along each path. The syntax
hash identifies the language. The output tree can vary between experiments.

```sh
make
python3 -m search.synthesize --config experiments/weighted-31.json --out obj/synthesis/31
python3 -m search.synthesize --config experiments/weighted-root.json --out obj/synthesis/root
python3 -S verify_certificate_v3.py obj/synthesis/root/proof.jsonl \
    --profile weighted-synthesis-v3 --config experiments/weighted-root.json --summary
python3 -m synthesis.solve obj/synthesis/root/proof.jsonl tests/fixtures/priority/mixed-g5.wcnf
```

The root experiment at 1.3803 covers arbitrary positive integer soft weights
and clause widths. It selects three tests from 29 choices and closes every
case using local proofs. Replay reports `verified` with no external lemmas
or manual subtrees. The [degree-three measure](search/TRIPLES.md) improves
the bound to **`O*(1.365676519989626^m)`** with the same guarantees. Run
`make synthesis-triples` to fit the coefficient and rebuild the policy.
The [matching variant](experiments/weighted-root-matching.json)
is `conditional` on its polynomial terminal. The exact finite experiments
report optimality only for their stated inputs and grammar. For Weighted Priority,
the [short-clause measure](search/SHORT_CLAUSES.md), [incidence
bounds](search/INCIDENCE.md) and [choice of degree-five centres](search/MARKED.md)
give a **conditional** upper bound of `O*(1.299671708571617^m)` under the
declared structural lemmas. The last experiment is `experiments/priority-marked.json`.
Replay checks the full fallback policy and a fresh rational tangent for
each refined system. [Four concrete WCNFs](search/MARKED.md#attained)
attain all supporting inequalities of the last system. Its lower endpoint
also applies to exact one-step prices for that policy and measure.

Use `make synthesis` for the nine standard results, `make check-synthesis` for
the fast suite and `make check-synthesis-long` for isolated discovery, the
complete finite bench, ablation, joint fitting and solver comparisons.
`make check-synthesis-observations` certifies that at 1.3803 the three-variable
bench needs exactly two neighbour inspections in the stated local language.
It also verifies the tight two-inspection price of about 0.944943.
`make check-synthesis-exhaustive SYNTHESIS_JOBS=6` includes both suites,
stress tests of joint masses with up to eight coordinates and a comparison of the general,
component, degree-three and finite strategies on all 16,268,885 normalized inputs.
For [multisets with weights 1 and 2](search/SYNTHESIS.md#weights), run
`make check-synthesis-weights`. It verifies a separate census of 1,222,568,958
normalized inputs and runs four strategies on all 1,178,846 inputs in the
smaller domain with up to three variables and five clauses.
The [guide](search/SYNTHESIS.md) describes the proof boundary, partial
imports, resource limits and the coupled Min-Ones experiment.

After `make synthesis`, run `python3 -m search.bundle --only 31 root triples-fit`
to package a portable verifier and the selected certificates in
`obj/synthesis/replay-selection.zip`. For a full deterministic archive
use `make synthesis-replay`. Extract `obj/synthesis/replay-v3.zip` and run
`python3 -E -S recheck.py --all` in the `replay-v3` folder.
The full archive covers 421 experiments with the Python
standard library, including the 399 ablations and negative controls.

## Certificate explorer

Run `make visualize` and open [obj/priority/index.html](obj/priority/index.html)
in a browser. The target reuses `obj/priority/proof.jsonl` or generates the
1.30275 certificate if it is missing. The HTML works offline, including
search and navigation. The interface is in Russian and retains the original
proof IDs.

For a synthesis certificate, run
`python3 visualize.py obj/synthesis/root/proof.jsonl --html obj/synthesis/root/index.html`.
The viewer replays the v3 proof, orders leaves by exact cost and links each
inspection path to its local proof. An incomplete `candidate.jsonl` shows
the remaining obligations. Use `make check-synthesis-ablation` to build
the offline A–D comparison in `obj/synthesis/ablation/index.html`.

The v2 priority profile has three linked views.

* **Граф алгоритма** starts at the root of the fixed policy. Follow yes
  edges right and no edges down. Select a test to inspect its predicate,
  or an action to see its assumptions and branch families.
* **Дерево выполнения** shows recursive calls on three bundled WCNF
  examples. Select a node to expand it. **Формулы и упрощения** compares
  clauses before and after each assignment, including cleanup and penalties.
  The tree uses the concrete solver, with cleanup witnesses replayed by
  Python. It stops at terminal procedures and does not compute the optimum.
  A link to a certificate case indicates the same dispatcher decision and
  both exponent vectors. The proof bounds can also cover other transitions.
* **Анализ сложности** opens on the highest branch cost. Rows and columns
  give the left and right clause drops. Each cell shows the maximum among
  its cases, with 9 covering all larger drops. The variant menu selects
  an individual case, including its monomials, exact cost and policy path.

```sh
python3 visualize.py                         # local viewer, prints its loopback URL
python3 visualize.py path/to/proof.jsonl     # start with another proof
python3 visualize.py --wcnf example.wcnf --html example.html
python3 visualize.py proof_tree.json --html proof.html
```

In the local viewer, drop a file or use **Открыть файл**. With the v2 priority
profile, a small all-soft `.wcnf` file adds an execution tree. The viewer
limits inputs to 256 clauses and 4096 literal occurrences and marks any
subtrees omitted by its 255-node budget. Tree generation needs the built
`maxsat_prover` worker. Certificates go through the repository verifier
before display. The viewer accepts v1
Weighted MaxSAT JSON and JSONL and all registered v2 and v3 JSONL profiles.
Compatibility and fold proofs show strategy trees with clause snapshots.
Min-Ones and signed profiles have a simpler record and report view.
The standalone HTML embeds one checked result. Loading other certificates
requires the local Python process. The viewer uses only the standard library.

## Stage 1 compatibility certificate

Run from the repository root. The C++ worker searches afresh. The Python
driver checks its entire output before replacing the destination file.
Omitting `--out` sends the checked JSONL to stdout.

```sh
make check-v2
work=$(mktemp -d)
./maxsat_prover generate-v2 --profile weighted-compat-v1 --target 13803/10000 \
    --depth 3 --inspections 2 --out "$work/proof.jsonl" --unresolved "$work/open.jsonl"
python3 verify_certificate_v2.py "$work/proof.jsonl" --profile weighted-compat-v1 \
    --report "$work/report.json"
```

This profile uses rational `q > 1` and the single feature `m`. The two
search limits default to 3 and 2 and accept integers from 0 through 3.
The report gives `origin=derived` for the fixed dispatcher and
`status=conditional` because the matching terminal is an external lemma.
The 2224 graph nodes at the pinned target include the dispatcher and terminal.
At `--target 1.30275` the command exits unsuccessfully with 2 strict,
111 balanced and 4 minority obligations in the separate JSONL log.

The stream contains a header, nodes with unique positive IDs in arbitrary
order, and a final root reference. The dispatcher names every case and the
terminal. Inspections require every possible tail choice. Each strategy edge
records the objective offset, signed feature difference and child ID.
The checker reconstructs transitions, coverage, progress and exact costs
from the selected profile. It checks the unit budget at strategy roots.
Shared nodes require identical contexts. Rational pairs have a positive
denominator.

The C++ API in `include/measure.h` also evaluates a proof with a supplied
integer feature map and rational bases. Use `mass(proof, potential)` followed
by `evaluate(terms, bases)`. Open templates only give bounds on global
features. A new potential needs its own feature justification before it
can be used in a verification profile. For unknown scenarios,
`pareto_group_covers` returns the complete nondominated frontier without
assuming a local budget. Give each action one cost per scenario and flatten
scenario-dependent rows into distinct integer IDs.

## Stage 2 local rewrites

```sh
make check-fold
work=$(mktemp -d)
./maxsat_prover generate-v2 --profile weighted-fold-v2 --target 13803/10000 \
    --out "$work/fold.jsonl"
python3 verify_certificate_v2.py "$work/fold.jsonl" --profile weighted-fold-v2 \
    --report "$work/report.json"
```

The build synthesizes `obj/fold.json` and compiles the 99 strict reductions
into the generator. To export and audit the catalog separately, run
`python3 fold_synth.py --out catalog.json` and `python3 verify_fold.py catalog.json`.
The checker reconstructs all 228 canonical adjacent pairs of degrees 3–5.
It checks equivalence by expanding each output group into choices of
original positions. A separate lower bound counts distinct nonempty
cofactors to certify the minimum length in the
[single-use tail model](docs/research/research-weighted-fold.md).

The new profile maximizes reward. A fold stores the internal variables,
fresh signed selector heads and original clause IDs. The verifier derives
the merged weights, reward offset and normalized child from the parent.
It needs no catalog at replay time. The C++ API in `include/block.h`
enumerates candidates on normalized formulas. Explicit variables must be
fully exposed. Opaque tails may overlap. Keep the chosen block to recover
the best assignment to both eliminated variables with `restore_fold`.
A guard deletion removes one occurrence of the guard literal. The rank
is the pair of clause and occurrence counts. Both accelerations must
decrease rank without increasing the measure. The original matching
dependency still applies to the dispatcher.

For a separate [concrete two-tail experiment](docs/research/research-weighted-two-tails.md),
supply a local block with two distinct opaque tail IDs. Each head lists
signed internal variables. Enumeration is exponential in their number.

```sh
cat > "$work/block.json" <<'JSON'
[{"head":[1],"weight":2,"tails":[1]},
 {"head":[1],"weight":3,"tails":[2]},
 {"head":[-1],"weight":4,"tails":[]}]
JSON
python3 fold_synth.py --two-tails "$work/block.json" --out "$work/rule.json"
python3 verify_fold.py --two-tails "$work/rule.json"
```

The output records the weight comparison, replacement clauses, reward
offset and four recovery assignments in false-tail mask order. This
concrete experiment is separate from the symbolic dispatcher profile.

## Stage 3 weighted priority certificate

`weighted-priority-v2` checks the base policy without optional folds at
`q = 5211/4000 = 1.30275`. All clause weights are positive integers.
The objective is minimum unsatisfied weight.

```sh
make certificate-weighted-priority
make check-weighted-priority
python3 verify_certificate_v2.py obj/priority/proof.jsonl --profile weighted-priority-v2
```

The Make target runs the following generator, verifies the stream again
and saves the report, policy and lemma registry beside the certificate.

```sh
./maxsat_prover generate-v2 --profile weighted-priority-v2 --target 5211/4000 \
    --policy profiles/weighted_priority.json --out obj/priority/proof.jsonl \
    --unresolved obj/priority/open.jsonl
```

The expected result is **conditional** with zero open cases, 726 nodes
and 667 branch cases across 14 families. The tightest branch is
`singleton-branch/5/1/binary=0` with cost about 0.99999631618.
The bound `O*(1.30275^m)` relies on the structural statements in
[the registry](profiles/priority_lemmas.json). Section references point to
[the priority analysis](docs/research/research-weighted-priority.md).
The checker trusts these statements about local structure, cleanup and
polynomial algorithms. It checks their numerical consequences with exact
fractions. The report lists each assumption and the decisions that use it.

The ordered stream starts with the fixed policy and bases in the order
`q,A,B,C,U,V`. C++ enumerates signed pair patterns, erased supports and
local widths. Python independently reconstructs the support histograms
and checks terminal and induction inequalities. Each decision records
positive tests and preceding exclusions prefixed with `!`. Both children
share the parent observations. In a branch record, `forest` contains the
number of erased slots, fully erased triples and fours, live resolutions
of triples and fours, and slots shared by multiple erased variables.
The verifier checks the worst permitted allocation, including the unit
budget and the switch to low degree. Drop 9 represents all drops from 9
onwards, with a checked base and monotone ratio.

The numerical [regression table](tests/fixtures/priority/reference.json)
maps all 78 research constraints to proof nodes. Tests generate the
certificate in a temporary project without this table or the research
checkout. For differential tests, put the research checkout at
`../weighted_maxsat_np/` and run `make check-weighted-reference` or
`make check-minones-reference`. An existing `weighted_maxsat_np/` inside
the project takes precedence.

```sh
python3 -m priority.solve tests/fixtures/priority/five-0.wcnf --witness \
    --trace obj/five-0.jsonl
```

Each data line gives a weight followed by signed literals and a final zero.
All clauses are soft. The witness lists true variable IDs. The solver
recovers an optimum by repeated restrictions and reverses the initial
cleanup. Trace mode replays cleanup offsets, local assignments, autarky
partners and the final injection. Concrete cleanup rejects opaque tails.
The proof handles unknown tails through bounds on possible mergers.

## Stage 4 Min-Ones 3-SAT

`minones-v2` synthesizes six optimal local covers for the fixed templates
and checks a deterministic `O*(2.3776^k)` strategy without a SAT oracle.
The five coupled branches are supplied manually. The conditional report
lists the fixed rules and the packet lemma used for derandomization.

```sh
make check-minones
python3 -m minones.solve obj/minones/proof.jsonl tests/fixtures/minones/example.cnf 3
```

Use `make certificate-minones` to regenerate the full proof, standalone
repair certificate and report in `obj/minones/`. See the [profile guide](minones/README.md)
for replay commands, the packet argument and the variable-cost adapter.

## Stage 5 Counterexample-guided search

Run `make check-search` to regenerate the four experiments in `obj/search/`
and test independent replay. The [search guide](search/README.md) describes
limits, witnesses, the fixed-system optimum and the assumptions behind each bound.
The two new profiles ship with certificates that can be checked without a build,
search history or numerical packages.

```sh
python3 -S verify_certificate_v2.py certificates/minones-components-sat-v2.jsonl --profile minones-components-sat-v2
python3 -S verify_certificate_v2.py certificates/signed-conditions-v2.jsonl --profile signed-conditions-v2
```

The component bound of `2.308^k` assumes a subexponential polynomial-space
3-SAT algorithm. The example DPLL solver only checks small inputs.
For OR/AND the signed frontier gives `1.51288^m` at penalty ratio 3,
conditional on the structural and graph lemmas listed by the verifier.

## Interactive exploration

```sh
./maxsat_prover interactive
# or replay an interactive search:
./maxsat_prover interactive < solve.txt
```

The session holds only the current, unresolved templates. Start with `add`,
refine with `addpos` or `empty_divide`, then run `branch` to remove every
case whose strategy passes the target. Subsequent operations see only the
remaining cases. This is exploratory: selecting classes or discarding a
case manually does not certify the full dispatcher.

| Command | Purpose |
|---|---|
| `add NAME P N ANY\|SINGLETON` | Start a weighted root template (`a` is short for `ANY`). `SINGLETON` makes the sole negative clause a unit. |
| `addpos NAME` | Read required literals on the next line, forbidden literals on the line after that. Expose a variable in the first matching tail in each remaining template. |
| `addlit P N ANY\|SINGLETON` / `sv [MASK]` | Add or enable a neighbour class / select enabled classes by a binary mask in the displayed order. |
| `branch` / `simple_branch` | Filter using plain assignments and then groups / filter using plain assignments only. |
| `set TARGET` / `depth N` | Set an exact target (e.g. `sqrt2`, `13803/10000`, or `1.3803`) / bound additional residual branching (`0..3`). |
| `empty_divide I [CLAUSE]` | Split template `I` (`-1` for all) into empty-tail and nonempty-tail cases. With no clause ID, choose the split minimizing the higher child branching cost. |
| `target I` / `drop I` | Keep only formula `I` / remove formula `I`. |
| `print I` / `head N` / `printall` | Print one case with its assignment table and vector / list the first `N` formulas / print all cases. Formula indices start at zero. |
| `printworst` / `stats` | Print the formula with the largest branching factor / show the minimum and maximum. |
| `factor` | Read a branching vector on the following line and show its branching factor. |

[`solve.txt`](solve.txt) demonstrates the cycle on a `(3,1)` template:

```text
set 1.3803
depth 0
add x 3 1 a
branch
empty_divide 0 4
branch
addpos y
-x

branch
```

The blank line after `-x` means no forbidden literals. `T4+` after
`empty_divide 0 4` means nonempty, not true; the split itself does not
remove any clauses. The manual search checks ordinary assignments and
can use the visible literals in the rare clause for restricted branches.
The default exposure classes are `(1,2)`, `(2,1)`, `(2,2)`, `(3,1)` and
`(1,3)`. They do not change the certified dispatcher's degree list.

To emit a certificate independently of the interactive session:

```sh
printf '13803/10000 3 2\n' | ./maxsat_prover generate > pre_certificate.jsonl
python3 stitch_certificate.py pre_certificate.jsonl proof_tree.json
python3 verify_certificate.py proof_tree.json
```

`generate` takes `TARGET DEPTH [INSPECTIONS]` (default inspections `0`). It
writes only JSONL to stdout and returns nonzero with no output if an
obligation remains unresolved.

## Verification contract

`weighted-maxsat-local-proof-v1` has two all-weighted dispatcher profiles:
`sqrt2-priority-v1` (no adaptive inspections) and
`bounded-degree-refinement-v1` (adaptive inspections). The historical
unweighted format and imports are not supported.

The dispatcher first normalizes, eliminates pure variables and applies
weighted `(1,1)` resolution to a fixpoint. It then dispatches higher degrees
using the fixed analytic vectors `(3,2)` and `(4,1)`, before handling `(2,2)`
and `(2,1)` with a nonunit rare clause, in that order. If only `(2,1)`
singletons remain, the terminal is weighted edge cover with penalties,
reducible to maximum weighted matching. This is an analytic terminal of the
profile, not an implemented matching solver or an instance certificate.

An explicit local variable has no occurrences in opaque tails or outside its
neighbourhood. Every input clause instance has a stable ID and its own
positive weight. Exposure keeps existing IDs and weight symbols; new input
clauses receive fresh IDs, tails and weights. The checker independently
reconstructs every required placement, rejects missing children, and checks
strategies for **all** positive weights and tail truth values. Signed
substitutions cover the required rows exactly or by dominance on the sets of
satisfied clause IDs. Weighted resolution uses `min(a,b)` for the resolvent
and `max(a,b)` for the offset. A tail-only clause still counts in `m`.

`offset` is an objective contribution, `Δm` is a clause-count change, and
`W_q = Σ q^(-Δm)` is the cost of the recursive leaves. The displayed branching factor is numerical; the search and verifier compare
`W_q` exactly in `Q` or `Q(√2)`.
The [historical handoff](docs/weighted-maxsat-handoff.md) documents the
baseline and the matching reduction. No literature priority is claimed.
