# Prime-power displacement trees

Suggested PR title — Classify the exact Vandermonde valuation of displacement trees on four or more points

For $d\ge3$ on $d+1$ nodes at step $p^s$, $s\ge1$, a polynomial satisfying the exact law for every tree and all counts exists iff $p\mid d$ and either $p>2$ or $s\ge2$. One witness is $X+X^d$.
A leaf and its first fork rule out $p\nmid d$. For independent labels, Taylor coefficients through $d+p-1$ give an iff criterion, with the last $p-1$ coefficients constrained only where at least one label is nonzero.
Equivalently, test two nested families of forks per ordered pair of labels, with $0\le i\le p-2$ and $0\le n\le p-1$.
At step two, for labels satisfying the criterion, exactness holds iff all counts are odd. Any even count forces an extra factor of two on every tuple.

## Verification

- Lean 4.36.0, `Init` only, warnings as errors, 166 public theorems including the adapted polynomial lemmas.
- All 166 dependency reports passed. Eleven use no axioms. The others use subsets of `propext`, `Classical.choice` and `Quot.sound`.
- `leanchecker -v Rigidity` and `leanchecker --fresh Rigidity` both exited 0.
- Python ran 180,960 checks in each of three modes, `-I -B`, `-I -O -B` and `-I -B -W error`.
- All three outputs have SHA-256 `90eb83d06bd5a0d3218cc8d907385cb956b0449dd53402d2be9c82676645edcc`.

Branch `feat/higher-order-padic-odd-walls-and-kpoint-trees`
Local commit `5acf69177fe6de5bede3eca51738f9f9d53aefd5`

The largest test tree has $(p-1)^2+1$ leaves. Can a different family lower this maximum for general $p$?
