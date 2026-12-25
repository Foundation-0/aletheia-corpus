# Lean formalization of the stability bound for mixed discriminants

[FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof of the mixed-discriminant and permanent bounds with Claude Opus 5.6 in [PR #2800](https://github.com/1337isnot1337/solved-conjectures/pull/2800). The [submitted revision](https://github.com/1337isnot1337/solved-conjectures/commit/85b98405b45e888d0eadd2a4665f6b8da6c26c52) passed the [Lean audit and kernel replay](https://github.com/1337isnot1337/solved-conjectures/actions/runs/51189250129/job/158103971118).

The Lean module proves the mixed-discriminant theorem of [README.md](README.md) with the constant $`1/50`$, for every order $`n\ge2`$. The main statement is `BapatGurvitsStability.exponential_bound`. It has no unproved hypotheses.

**Lean excerpt**

```lean
theorem exponential_bound (n : ℕ) (hn : 2 ≤ n)
    (A : Fin n → Mat n) (hp : ∀ i, (A i).PosSemidef)
    (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1) :
    (mixed A).im = 0 ∧
      (n.factorial : ℝ) / (n : ℝ) ^ n * Real.exp (varianceSum A / 50) ≤ (mixed A).re
```

In words: let $`A_1,\ldots,A_n`$ be complex positive semidefinite matrices of order $`n`$ with trace one and sum $`I`$. Then their mixed discriminant $`D`$ is real and

```math
D\ge\frac{n!}{n^n}\exp\left(\frac1{50}\sum_{i=1}^n\|A_i-I/n\|_F^2\right).
```

The matrices may be singular and need not commute. The constant $`1/50`$ does not depend on $`n`$ or on the matrices.

The definitions are:

- `Mat n` is the type of complex matrices of order $`n`$.
- `mixed A` is the coefficient of $`z_1\cdots z_n`$ in $`\det(\sum_i z_iA_i)`$, computed in the ring of polynomials in $`n`$ variables.
- `varianceSum A` is the sum of $`|(A_i)_{jk}-\delta_{jk}/n|^2`$ over all $`i,j,k`$, which is $`\sum_i\|A_i-I/n\|_F^2`$.

The module also proves the permanent bound (2) of [stability.md](stability.md), in exponentiated form.

**Lean excerpt**

```lean
theorem permanent_bound (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    (n.factorial : ℝ) / (n : ℝ) ^ n * Real.exp ((∑ i, ∑ j, (A i j - 1 / n) ^ 2) / 50) ≤
      A.permanent
```

It follows from the main theorem for diagonal matrices, since the mixed discriminant of the diagonal matrices formed from the rows of $`A`$ is the permanent of $`A`$ (`mixed_diagonal`).

## How the proof differs from the written one

The plan is that of stability.md: eliminate one variable at a time, keep a variance term inside the capacity infimum, and compare the variance terms at the all-ones point and at an arbitrary positive point. Three parts are different.

- **No ternary determinantal representations.** stability.md uses the theorem of Helton–Vinnikov and Lewis–Parrilo–Ramana. Lean proves instead that a sum of a convex function over the roots in one coordinate direction is convex along segments of the orthant (`TPos.sum_rts_le`). The largest root is convex, the sums of $`k`$ roots again form a hyperbolic family, and the general case follows by summation by parts.
- **The elimination step.** For a stable form $`p`$ of degree $`n`$ in $`n`$ variables let $`q=\partial_0p|_{z_0=0}`$, and let $`U`$ be the variance term of stability.md. The theorem `step` bounds the change of $`c_nU`$ by the logarithmic gain of the elimination, after a scaling of the eliminated variable. The convexity statement replaces the trace identities (8) of stability.md.
- **Singular matrices.** Lean first proves the bound for positive definite $`A_i`$. It then replaces $`A_i`$ by $`(1-s)A_i+(s/n)I`$ and lets $`s`$ tend to zero.

The constants of the induction (`cc`) are

```math
c_1=0,\qquad c_2=\frac18,\qquad c_n=\frac{2n-1}{96(n-2)}\quad(n\ge3).
```

They satisfy $`c_n\ge1/48`$ for $`n\ge2`$. The final comparison (`compare_diag`) is the argument for (12) in stability.md, and gives the constant $`50`$.

## Coverage

Covered: the full mixed-discriminant theorem with constant $`1/50`$, and the permanent bound (2).

Not covered: the general bound (1) of stability.md for balanced real stable polynomials with nonnegative coefficients. The elimination and the capacity induction (`capacity`) are proved for stable forms that are positive on the closed orthant away from zero. The comparison (12) is proved only for determinants. The weaker bound with $`1+V/50`$ in place of $`\exp(V/50)`$, which follows from $`e^x\ge1+x`$, is not stated separately.

[Lean source](../../lean/Conjectures/BapatGurvitsStability.lean)
