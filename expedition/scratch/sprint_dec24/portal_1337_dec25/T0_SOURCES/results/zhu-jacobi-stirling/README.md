# Zhu's generalized Jacobi–Stirling conjecture

[Catalogue](../../CONTENTS.md) · [Disproof](PROOF.md) · [Sources](SOURCES.md) · [Independent audit](AUDIT.md)

## Result

The unweighted generalized Jacobi–Stirling row polynomials do not form a coefficientwise Hankel-totally-positive sequence. With the source parameters renamed, put

```math
J_{0,0}=1,\qquad J_{n,k}=J_{n-1,k-1}+(ak^2+bk)J_{n-1,k},
\qquad P_n(x)=\sum_{k=0}^n J_{n,k}x^k,
```

where entries outside the triangle are zero. The exact determinant identity is

```math
\det(P_{i+j}(x))_{0\le i,j\le2}
=2x^3\bigl[(a+b)(2a+b)(3a+b)-2a^2x\bigr].
```

The coefficient of the monomial a squared times x to the fourth power is minus four. This disproves the complete universal conjecture. The same formula gives a negative determinant for every positive a, nonnegative b and x greater than the product (a+b)(2a+b)(3a+b) divided by twice a squared. In particular, the strictly positive choice (a,b,x)=(1,1,13) gives −8788.

The conjecture is the unweighted assertion in §5.2 of Zhu's paper, immediately after equation (5.10). Proposition 5.7 concerns the different factorial-weighted sequence.

## Review and priority

A separate internal audit checked the source normalization, derived the polynomial identity independently, and verified the strict interior counterexample. The [source audit](SOURCES.md) records primary and adjacent papers, both search engines, and public solution archives. No earlier disproof was located within the stated search scope. The audit lists the source-access and indexing limits.

**Independent result.** Joshua W. Davis reached the same 3 by 3 counterexample independently. His paper dates the computation to 8–10 November 2026, and it was posted on Zenodo on 21 November 2026: [Hankel positivity of row polynomials of column-weight triangles](https://doi.org/10.5281/zenodo.24332239). The paper derives it from a general statement. For any triangle with T(n,k) = T(n-1,k-1) + w_k T(n-1,k), the top coefficient of the leading k by k Hankel determinant is the Hankel determinant of the forward differences of the weights at 0. For a quadratic weight with leading coefficient A that is -4A^2 at size 3, so every quadratic weight fails. The central factorial and Legendre–Stirling row polynomials are examples. [Version 2](https://doi.org/10.5281/zenodo.25562690) extends this and credits the Lean proof here.

**Lean status:** The [Lean proof](../../lean/Conjectures/ZhuJacobiStirling.lean) formalizes the recurrence, the actual matrix determinant and polynomial identity, the coefficient −4, the full quantified conjecture and its negation, and the stated negative region over linearly ordered fields. Its standalone strict source check, all-owned axiom audit and stock-kernel replay passed. The combined repository gate for this registration is pending.

## Reproduce

From the repository root:

```bash
python3 results/zhu-jacobi-stirling/verify.py
```

The standard-library script constructs sparse integer polynomials directly from the triangle recurrence and expands the determinant over its six permutations. It verifies the entire identity over the integer polynomial ring; the short hand proof is in [PROOF.md](PROOF.md).

## Source

Bao-Xuan Zhu, *Coefficientwise Hankel-total positivity of the row-generating polynomials for the output matrices of certain production matrices*, Advances in Mathematics 444 (2024), 109695, [doi:10.1016/j.aim.2024.109695](https://doi.org/10.1016/j.aim.2024.109695), [author manuscript](https://arxiv.org/pdf/2202.03793), §5.2, printed page 24.

Research and review: [issue 163](https://github.com/1337isnot1337/solved-conjectures/issues/163).

## Further results, not separate conjecture resolutions

Issue #163 already published the identical symbolic negative minor. The newer Bessel-zero characterization of numerical Hamburger and Stieltjes moment parameters is retained without changing the Lean coverage of the earlier disproof.

[Numerical moment classification](NUMERICAL-MOMENTS.md) · [Supplement audit](MOMENT-AUDIT.md)

## Prove2Me submissions

- [A negative coefficient in the first three-by-three minor](../../integrations/prove2me/missions/zhu-jacobi-stirling/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_60/hex_bb/Sol_Prove2MeZhuJacobiStirling_negative_coefficient.lean) · [@Yasufumi Nakata](https://prove2.me/submissions/775eb8bb-5fdd-47e6-975c-717ad0645aa2) · 2026-12-08

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
