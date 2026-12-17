# Malek’s transform and the norm of the second permanental compound

*Joint work with Cinna Davis, building on [Malek’s conjecture](../../results/malek-subpermanent/README.md) and the [Perron root of permanental compounds](../../results/perron-root-permanental-compounds/README.md).*

At degree two, Malek’s inequality is an identity for the sum of all entries of the second permanental compound $P(A)$. The same sharp difference survives passing to the largest singular value. For a nonnegative doubly stochastic $A$ of order $n\ge3$, with $T=J-(A-J)/(n-1)$, $\ell=1/(n-1)$, $N=\binom n2$, $R=\lVert A-J\rVert_F^2$ and $V$ the variance of the row and column sums of $P(A)$,

```math
\lVert P(A)\rVert_2-\lVert P(T)\rVert_2
\ge\frac{(1-\ell^2)R}{2N}+\left(\frac12-\frac{\ell^4}{1-1/n-\ell}\right)V .
```

The coefficient of $R$ is sharp, with equality exactly when $AA^\top=J+\lambda(I-J)$. Splitting the symmetric square into the two invariant summands, and using that a pair vector has no diagonal, improves the variance coefficient to at least $7/20$ uniformly for every $T_t=J-t(A-J)$ with $0\le t\le1/2$, against $1/8$ from the first form at order three. A three-by-three directed example has Perron difference at most $3/28$, below the sharp norm term $1/8$, so the norm bound does not pass to Perron roots without symmetry.

Read [the note](NORM.md) for the statements and proofs.

## Reproduction

Run from the repository root with Python 3.10 or later:

```bash
python3 research/malek-compound-norm/check.py
```

The checker uses only the standard library and exact rational arithmetic. It prints `PASS` followed by the SHA-256 digest of its deterministic record and is byte-identical under `-I -B`, `-I -O -B` and `-I -B -W error`.

## Scope

Written proof with finite exact checks. It has had no independent review and no Lean verification. Nothing here changes the solved-conjecture count or any verification label.
