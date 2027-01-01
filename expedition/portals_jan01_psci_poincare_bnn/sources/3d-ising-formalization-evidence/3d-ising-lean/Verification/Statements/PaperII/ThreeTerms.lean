import Verification.Statements.PaperII.Model

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-! ## Three consecutive terms

### Background · The separate single-row construction

`critRowBracket` and `critRowY` belong to Theorem 8.2. For C106 skip to `heatD`.
C106 uses `critY N`, the root determined by the first `N` rows.
-/

/-- The bracket of (eq:critical-row):
`8(n + 1)(n + 2) 4^{-n²} Σ_{k=0}^{2n²} a_{n²,k} / binom(n² + n + k + 1, n² + 1)`, with
`a_{n²,k} = [y^k] B_{n²}(y)`. It uses the single row `n²` of the integers. -/
def critRowBracket (n : ℕ) : ℚ :=
  8 * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 4 ^ (n ^ 2) *
    ∑ k ∈ Finset.range (2 * n ^ 2 + 1),
      (Bpoly (n ^ 2)).coeff k / (Nat.choose (n ^ 2 + n + k + 1) (n ^ 2 + 1) : ℚ)

/-- `ŷ_n` of (eq:critical-row): the `(n + 2)`-th root of the bracket. -/
def critRowY (n : ℕ) : ℝ := (critRowBracket n : ℝ) ^ (1 / ((n : ℝ) + 2))

/-! ### The limiting sequence and its finite approximations -/

/-- `D(d) = p(d) - 2p(2d) + p(3d)`, so that `secondDiff heatP d = D(d)/d²`. -/
def heatD (d : ℝ) : ℝ := heatP d - 2 * heatP (2 * d) + heatP (3 * d)

/-- `b_j = j D(1/j)`. C106 proves `b_j = j⁻¹ lim_N H_N(1/j)` for `j ≥ 4`. -/
def heatB (j : ℕ) : ℝ := (j : ℝ) * heatD (1 / (j : ℝ))

/-- `b_{N,j} = H_N(1/j)/j` for `j ≥ 4`. Each value uses the first `N` coefficient
rows and the largest root at order `N`. Neither `K_c` nor `α` is an input. -/
def heatBN (N j : ℕ) : ℝ := secondDiff (heatPN N) (1 / (j : ℝ)) / j

/-- Denominator in (8.13). Under (8.10), C106 checks both denominators before
interpreting the quotient as an estimator. -/
def heatThreeDenom (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) + 1) * (b (j - 1) * b (j + 1)) - (j : ℝ) * b j ^ 2

/-- Three-term quotient `A_j(b)` in (8.13). Use `b = heatBN N` for the finite data
and `b = heatB` in the inner limit. In both cases the indices are `j−1, j, j+1`. -/
def heatThree (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) ^ 2 * b j ^ 2 - ((j : ℝ) ^ 2 - 1) * (b (j - 1) * b (j + 1))) /
    (((j : ℝ) + 1) * (b (j - 1) * b (j + 1)) - (j : ℝ) * b j ^ 2)

end IsingGalois
