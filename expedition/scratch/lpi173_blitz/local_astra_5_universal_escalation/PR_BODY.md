## Higher Frobenius towers and dyadic Schatten inequalities

Over $\mathbb F_5$, $1+x+x^{10}$ avoids zero and $1+x+3x^5-2x^{10}$ vanishes at three. They have the same formal derivative, constant term and sum of Frobenius coefficients. Once we go beyond degree $p$, those data no longer decide which polynomials qualify.

For $k\ge1$ and $d=kp$, the study proves that the exact test is $G(x)\equiv cx+H(x^p)\pmod p$, $\deg H\le k$, with $c\ne0$ and $H(r)+cr\ne0$ at every residue. Synthetic division at a prescribed root gives a uniform count of shorter coefficient strings, hence the density

$$
\frac{p-1}{p^{kp+1}}\sum_{j=0}^{p}(-1)^j\binom pj p^{\max(0,k+1-j)}.
$$

Different leaves of an iterated difference tree can now have different polynomials. Taylor expansion takes the derivative on the left and retains the polynomial on the right, so every slope except the rightmost enters the unit multiplier. For $V\ne0$, the rightmost leaf alone decides whether the $(kp+1)$-row determinant attains $W+v_p(V)$. It does iff its top coefficient is a unit. The lift computes each successive digit and proves uniqueness in the starting coset.

For rectangular integer matrices the step from four factors to arbitrary $q=2^m$, $m\ge1$, comes from reading $S_q(AB)$ as an alternating cycle of $A^\top A$ and $BB^\top$. Contracting adjacent pairs then doubles the length covered by the trace inequality.

$$
\operatorname{tr}(A_1\cdots A_q)^q\le\prod_i S_q(A_i),\qquad
qt\left|\operatorname{tr}(A_1\cdots A_q)\right|\le\sum_i w_i S_q(A_i)
\quad (w_i,t\ge0,\ t^q\le\prod_i w_i).
$$

The proofs include exact equality tests, symmetric Gram factors, a centred moment floor and sharp alternating cycles. Four positive semidefinite factors can have product trace $-1$. A balanced signed eight-cycle attains $-65\,280$.

## Verification

The [study](studies/higher-frobenius-and-schatten-2m/README.md) includes the elementary arithmetic, iteration, determinant and finite sum arguments adapted from #231. It builds independently with Lean 4.36.0 and `Init`.

* 224 public theorems across 10 proof modules, including the supporting results adapted from #231. The audit module checks every theorem. Thirteen use no axioms and the union is `propext`, `Classical.choice` and `Quot.sound`.
* All 11 modules compile with warnings as errors and pass verbose and fresh kernel replay.
* The independent integer and rational checks cover 79,030 ambient coefficient strings, 1,693 cycles and 1,362 lifts. Three isolated runs agree byte for byte across 171,389 checks including 78 negative controls.

Run `./verify.sh` in the study directory.
