# Seven-clique Ramsey multiplicity

The proposed lower bound is $C_{89d}\ge323/31250000000=1.0336\times10^{-8}$.
The [19 December comparison](https://github.com/teorth/optimizationproblems/blob/4d32733ba08a705586ffdb36f1e308fc08c9a052/constants/89d.md) lists $77755207/10^{16}$.
The exact increase is $25604793/10^{16}$, just over 32.93%.
Both variants in Gupta's comparison have a coefficient below $7.7760569514\times10^{-9}$ at $t=179/400$.

The mixed common neighbourhood makes each colour pay for one marked vertex of a seven-clique.
At small squared degree bias this gives a change of measure improving a uniform bound by $10^{-23}$ per step.
At large bias the ordinary neighbourhood recursion suffices.

Lean 4.36.0 verifies the new reduction, the finite $21/N$ error and the obstruction theorem.
Every counterexample would refute a prior inequality on the same kernel after rational reweighting.
The Eriksson and Pinho inputs are explicit hypotheses. Their flag tables and the limit are outside Lean.
A separate integer recount reproduced both minima across 1,044 and 12,346 classes.
Both kernel replays passed with only the three standard axioms.
The three isolated Python modes agreed on 11 example kernels and rejected 15 mutations and two corrupt matrices.

This is one unrefereed improvement over the pinned catalogue. No global priority claim is made.
The study is in `studies/extremal-optimization-records-wave2/`. All changes remain local.
