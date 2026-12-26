# Dimension-free stability of the Bapat–Gurvits inequality

How far above the minimum must a mixed discriminant be if its matrices are far from uniform? [Eriksson, Section 8, problem 1](https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/versions/v1/ARR-2026-1PNT6T3FZ49QC8WS-v1.pdf#page=15) asked whether one positive constant works in all dimensions. **The answer is yes, with constant $`1/50`$.**

[Proof](stability.md) · [Source and proof audit](AUDIT.md) · [Exact checks](check_stability.py) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/1698)

## The bound

Let $`A_1,\ldots,A_n`$ be complex Hermitian positive semidefinite matrices of order $`n\ge2`$ with trace one and sum $`I`$. Define the mixed discriminant $`D`$ and squared distance $`V`$ by

```math
 D=[z_1\cdots z_n]\det\left(\sum_{i=1}^n z_i A_i\right),
 \qquad V=\sum_{i=1}^n\|A_i-I/n\|_F^2.
```

Then

```math
 \boxed{\displaystyle
 D\ \ge\ \frac{n!}{n^n}\exp(V/50)
 \ \ge\ \frac{n!}{n^n}(1+V/50).}
```

[Gurvits](https://arxiv.org/abs/math/0406420) proved the lower bound $`n!/n^n`$ and characterized equality. The quantitative result controls the **sum** of the squared deviations even if many matrices each contribute very little. For example, if $`D`$ exceeds the minimum by at most one percent, then $`V\le50\log(1.01)\lt1/2`$, whatever the order. The matrices can be singular and need not commute.

## Why a coefficient estimate works

The determinant defines a probability distribution on monomials. Each exponent has mean one. The difference between $`n-1`$ and the sum of their variances is exactly $`V`$. The [proof](stability.md) estimates the probability of the squarefree monomial in terms of this difference for every balanced homogeneous real stable polynomial with nonnegative coefficients.

At each step we extract the linear coefficient in one variable. The remaining variables may lose their mean-one normalization. Keeping the variance term inside an infimum lets us control the change at compatible evaluation points. Ternary determinantal representations suffice, so the estimate continues to apply after extraction. A final rescaling estimate returns to the original point.

## Scope and credit

This result answers the full mixed-discriminant question. The diagonal specialization gives a quantitative permanent bound. The [earlier permanent argument](https://github.com/1337isnot1337/solved-conjectures/blob/403b0029642698dddd883d77f5b43be4428d5573/research/minc/nov20-independent/inequalities/uniform_frobenius_stability.md) already established a uniform constant in that subcase. The optimal constant and the [full Lih–Wang chord](https://github.com/1337isnot1337/solved-conjectures/issues/60) remain outside this result.

The proof was developed by OpenAI Codex in Cinna Davis’s [solved-conjectures project](https://github.com/1337isnot1337/solved-conjectures) during research on Lih–Wang. The question is due to Lluis Eriksson. The [audit](AUDIT.md) identifies the earlier theorems and the limitations of the priority search.

**Verification.** Written proof with author checks. There has been no independent review of the written proof. Run `python3 check_stability.py` in this directory for exact checks of the identities and examples. These checks play no role in the proof.

**Lean status:** full. [`BapatGurvitsStability.lean`](../../lean/Conjectures/BapatGurvitsStability.lean) and its submodules prove the mixed-discriminant bound and the permanent bound with no assumed theorem, by a route that avoids ternary determinantal representations. The more general bound for balanced real stable polynomials is not formalized. [FarzanAhmedHossain](https://github.com/1337isnot1337/solved-conjectures/pull/2800) formalized this result with Claude Opus 5.6. See the [formalization scope](FORMALIZATION.md).
