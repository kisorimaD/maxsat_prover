# Min-Ones 3-SAT certificate

The input is a signed CNF of width at most three and a Hamming budget
`k`. All clauses are hard. The solver returns true variable IDs and the
unspent budget, or JSON `null` if no solution exists. No SAT oracle or
external LP package is used.

```sh
make certificate-minones
python3 verify_certificate_v2.py obj/minones/proof.jsonl --profile minones-v2
python3 -m verifier.v2.repair obj/minones/repair.json
python3 -m minones.solve obj/minones/proof.jsonl tests/fixtures/minones/example.cnf 3
```

The first command generates both certificates and runs both checkers.
The full JSONL proof consists of a header, six covers, a manual coupled
rule, a repair table and a root. The standalone JSON document is the same
repair table, checked at the fixed base and mark price. Both checkers use
the supplied path. The optional `make check-minones-reference` compares
the search with the neighbouring research checkout.

## Local synthesis and assumptions

[The profile](../profiles/minones.json) supplies the six templates, actions,
priority and five coupled branches. The implementation ports the policy
search, repair algorithm and finite checks from the Min-Ones research code.
The algorithm fixes witness classification, the repair move grammar and
the role price parameterization (including η = 0.03455 and ρ = 0.07188).
The generator searches the marked prices and enumerates rational vertices
for the order distributions. It checks the rounded distributions again.

With `q = 1486/625`, `β = 1/q` and `μ = 7611/10000`, a node with r
disjoint marks has mass `q^k μ^r`. The C++ worker enumerates every
partial pinning and every matching on remaining unoccupied variables.
Rows are **all** satisfying assignments of the local clauses and marks.
The common exact cover engine minimizes the sum of the ratios
`β^(new ones) μ^(new marks − removed marks)`. The trigger guard contributes
one additional β per head. The three heads may have different witness types.

Every child retains the whole restricted parent. New marks strengthen
the child and never spend budget. Restoring pins spends exactly the
number of true pins. A removed mark has a true endpoint, so every triple
that contained the mark is satisfied. Pins cannot create positive triples.
Each added mark can touch at most one variable of a surviving working
triple. The priority tests cap new marks at 0, 1 or 2 when the global
maximum number of touched endpoints is 2, 1 or 0 respectively. This
proves the invariant from the unmarked root. The lexicographic rank counts
free variables first and unmarked free variables second.

At the terminal every working triple is disjoint from other blocks. A
witness for x is a clause (¬x,u,v) with at most one marked positive
variable. Each remaining triple has a distinguished variable without a
witness. A strong witness avoids marks and all distinguished variables.
Two strong heads give CHH. Otherwise use LHM with a head lacking a strong
witness in the M position. Each mark is PP. A clause (¬C₁,¬C₂,z) with
unmarked z triggers the coupled rule. The checker enumerates all 32,768
assignments before identifications. Strong pairs avoid both C variables
and their own head. Each branch adds at most one such pair. The two
triples are disjoint and z differs from both C variables by normalization.
Other identifications only restrict the set of parent assignments.

## Conditional bound and greedy-packet-v1

The terminal checker enumerates possible false clauses by sign and role.
It checks each request budget and computes the worst request followed by
the best target-compatible continuation. Each move fixes a variable.
An active block contributes one current one and contains at least one
target one. Dropping its head to zero keeps a nonempty residual pair.
Dissolving a block fixes a one. Thus on a compatible path the current
weight never exceeds the target weight.

For each nonempty target of each block, the product of compatible repair
shares is divided by β to the power of the target weight and multiplied by
μ for PP. Call the resulting ratio R. The verified rational distribution of
orders gives expected R above A = 1.000009 for every target.

The report is conditional on the following deterministic packet argument.
Use independent orders on disjoint blocks and packets of at most
`b = ceil(log₈(k+2))` blocks. A packet of s blocks has at most 6^s order
tuples and 7^s target tuples. Both counts are polynomial in k. For each
order tuple π and distinct product z of ratios, cover all targets whose
product is at least z at price 1/z. With d distinct local ratios there are
at most `D(s) = (s+1)^d` products, since their multiplicities suffice.
All products have polynomial bit length.

Assign each set fractional multiplicity `z Pr(π) / A^s`. For any target,
the exact thresholds alone give coverage at least one by independence.
The total fractional cost is at most `D(s) / A^s`. With u rows left, some
set costs at most `D(s) / (u A^s)` per new row, by averaging. Weighted greedy
therefore costs at most `(1 + s ln 7) D(s) / A^s`. This is at most one
for all sufficiently large s. At most one packet is short. For smaller
full packet sizes k itself is bounded, so the product of packet costs is
uniformly bounded in k.

Multiply the node mass by each tuple of packet prices to obtain launch
budgets. A covering tuple gives a compatible path with final budget at
least `q^(k − target weight) ≥ 1`, including outside insertions at β.
Prune a prefix only if even the largest suffix price cannot reach one.
Every surviving prefix extends to a launch, so traversal overhead per
launch is polynomial. The sum of launch budgets is bounded by a constant
times the node mass. Request shares sum to at most one, and depth-first
traversal has polynomial depth and space. This yields deterministic
`O*(2.3776^k)` time under the packet lemma.

## Variable prices

`minones.weighted.solve_weighted(solver, formula, costs, budget)` accepts
positive integer costs and defaults missing entries to one. For budget at
least n it enumerates the original assignments in time O*(2^k). Otherwise
it forbids unaffordable variables and links each remaining variable to
cost minus one copies by binary implications in both directions. The
expanded formula has O(nk) additional size. Projecting the result back
to the original variables preserves the exact cost.
