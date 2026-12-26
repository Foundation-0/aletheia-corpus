# LPI272G | Exact Delsarte certificates

## Verification

- `~/.elan/bin/lean DelsarteKissingBounds.lean` passed silently with Lean 4.37.1 and zero imports.
- All 72 theorems have guarded axiom audits. 17 use no axioms and 55 use only `propext`. No proof holes or declared axioms.
- `master` proves N f0 <= f(1) by bounding the double sum. Entries share a positive denominator B.
- The Lean statements assume nonnegative Gegenbauer matrix totals through degree D. The geometric proof of that hypothesis and arbitrary real Gram matrices are outside this formalization.
- Python 3.14.8 ran `verify_delsarte_kissing.py` with `-I -B`, `-I -O -B` and `-I -B -W error`. All exited 0 with byte-identical stdout.
- Stdout SHA-256 was `65438813000c66cc5652440d07fc48d8bfe8db69cc611a524155af47d2a4c0dc`.
- Exact expansion, factored sign, simplex, Bernstein interval, moment and cap checks passed. E8 passed all 240 row histograms, four contact roots and moments 1 through 6.

| Dimension | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 24 |
|---|---|---|---|---|---|---|---|---|---|
| D | 10 | 9 | 10 | 10 | 10 | 6 | 11 | 11 | 10 |
| LP upper bound | 13 | 25 | 46 | 82 | 140 | 240 | 380 | 595 | 196560 |

The ratios in dimensions 8 and 24 are exactly 240 and 196560. In every column the integer LP floor is optimal. The other seven unrounded ratios are certified upper bounds on the LP optimum.
For each rational off-diagonal distribution of mass R-1, all moments including the diagonal are nonnegative. Summing any LP polynomial gives R f0 <= f(1).
Python checks the finite prefix and bounds the tail using decreasing energy P_k² + (P_(k-1) - t P_k)²/(1-t²), with parity at -1. These distributions need not be codes.

## Frontier

For dot < -t0, let M bound the number of neighbors per point and H bound the positive polynomial value. Exact Bernstein subdivision gives N <= (f(1)+M H)/f0.
Each test below has a strictly positive cap value. Cauchy gives m(2 t0²-1) < 1 for m cap points in dimensions 5 and 7. In dimension 6 projection gives dot <= 1/51 in dimension 5 and a quadratic LP gives M = 10.

| d | t0 | M | H | Compensated ratio | Floor | Antipodal only |
|---|---|---|---|---|---|---|
| 5 | 77/100 | 5 | 99999/100000000 | 115849411653/2499999950 | 46 | 42 |
| 6 | 7/10 | 10 | 99999/100000000 | 826331073997/9999999800 | 82 | 72 |
| 7 | 87/100 | 1 | 49999/50000000 | 1401629950423/9999999700 | 140 | 126 |

The same LP obstructions have zero first moment and satisfy the nested Cauchy and quadratic projection counts tested here. These cuts cannot lower the floors. Joint cap geometry could give stronger constraints.
In dimension 5, excluding dots below -73/100 gives N <= 42. For hypothetical sizes 44 and 45, the gap polynomial forces at least 4 and 8 such unordered pairs respectively, or at least 13 and 16 below -7/10 using the second gap test.

## Classification

N0 covers [Odlyzko-Sloane and Levenshtein](https://arxiv.org/abs/2003.05547), [Musin's extension](https://arxiv.org/abs/math/0512649) and [Bachoc-Vallentin SDP](https://www.math.u-bordeaux.fr/~cbachocb/articles/kissingnumber.pdf).
N1 covers this pure Init implementation and exact search. The cap tests match the classical LP floors and fall short of the SDP bounds 45, 78, 135 in the cited paper. [Cohn's table](https://cohn.mit.edu/kissing-numbers/) also lists stronger bounds. No N2 claim.
