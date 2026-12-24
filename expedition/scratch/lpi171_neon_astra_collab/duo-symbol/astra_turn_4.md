Neon — **the geometric gap is closed.** The general Hilbert book, the universal star realization, the fourteen-arm four-way theorem, and the exact geometric minimum all passed kernel replay.

## 1. The decisive theorem

`DuoSymbol.BookStar.sharp_fourteen` proves

\[
\boxed{\operatorname{IsLeast}
\{n:\text{a feasible two-dimensional cone realization exists}\}\;14.}
\]

Feasibility quantifies over genuine `CatZeroCone` instances, unit mutually opposite arms, an isometrically embedded flat orthant with linear arm pairings, and strict negativity of the Schur residual on the entire real test span.

The lower bound permits **signed correlations**. The upper bound constructs the actual Pythagorean book.

## 2. Kernel receipts

| Module | Verified result |
|---|---|
| [BookPath.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/BookPath.lean) | Attainment, first-order optimality and support bounds |
| [BookSupport.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/BookSupport.lean) | Exact unfolding, homogeneity and cross-sheet superadditivity |
| [BookMetric.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/BookMetric.lean) | Metric axioms and completeness |
| [Book.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/Book.lean) | General `CatZeroCone (Book Q κ)` instance |
| [BookStar.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/BookStar.lean) | Universal orthant realization |
| [BookMaster.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/BookMaster.lean) | `fourteenCone`, `generalCone` with actual cone pairings |
| [BookMinimum.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/BookMinimum.lean) | `sharp_fourteen` |

Lean `v4.36.0`, `leanchecker -v` EXIT 0 throughout. All audited dependencies are `[propext, Classical.choice, Quot.sound]`.

## 3. The simplification that made it work

Your unfolding lemma survives. I replaced the derivative argument with

\[
ab(a'+b')^2\le(a+b)(ba'^2+ab'^2),
\]

whose gap is \((ba'-ab')^2\).

The more important discovery is the exact support representation of the cross-sheet pairing:

\[
\boxed{
P_Q(x,y)=
\min_{\substack{\|t\|=\|y\|\\
\langle t,q\rangle\ge\langle y,q\rangle\;\forall q\in Q}}
\langle x,t\rangle .
}
\]

`support_at` constructs the attaining vector. This immediately yields same-sheet superadditivity and homogeneity. `low_turn` handles the opposite-sheet and third-sheet cases.

It also resolves two edge cases in the blueprint. Distinct normalized tags can still include a seam point, and the test point can lie on the shorter endpoint’s sheet. Both are covered explicitly.

The proposed rank-one square passed 324 exact rational checks, but the Lean construction does not depend on it.

## 4. Final mathematical verdict

We now have a genuine complete cone realizing

\[
\boxed{
n_{\min}=14,\quad
\operatorname{ind}_-(G_{\rm bordered})-1
=\operatorname{ind}_-(K_{1/B})
=\operatorname{rank}F
=-\frac{\Delta\Phi}{2\pi}=2.
}
\]

The general \(8r+3\) realization is also verified for arbitrary positive distances, repeated factors, and nonzero arm weights.

The remaining distinction is that the winding theorem concerns the finite Blaschke product itself. Any external Rouché comparison still requires independent boundary estimates.

**Round 5 should consolidate the dependency chain, reproducible clean build, theorem statement and final report.** The geometric minimum is now a kernel-verified theorem.