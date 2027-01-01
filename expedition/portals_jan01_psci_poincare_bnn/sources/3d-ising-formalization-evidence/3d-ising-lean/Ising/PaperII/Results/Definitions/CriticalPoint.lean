import Ising.PaperII.Results.Definitions.Model

/-!
# Challenge, Part I, section 24: the critical point from single rows

A verbatim copy of section 24 of Part I of `IsingGaloisPressure/Challenge.lean` (checked by
`IsingGaloisPressure/compare.py`), used by C101 … C108.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-! ## 24. The critical point from single rows (revision 6a8987da; C101 … C108)

The bracket of (eq:critical-row), the three-term formula for the specific-heat exponent, and Euler's
continued fraction (eq:critical-continued-fraction). -/

/-- The bracket of (eq:critical-row) (08:131-138):
`8(n + 1)(n + 2) 4^{-n²} Σ_{k=0}^{2n²} a_{n²,k} / binom(n² + n + k + 1, n² + 1)`, with
`a_{n²,k} = [y^k] B_{n²}(y)`. It uses the single row `n²` of the integers. -/
def critRowBracket (n : ℕ) : ℚ :=
  8 * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 4 ^ (n ^ 2) *
    ∑ k ∈ Finset.range (2 * n ^ 2 + 1),
      (Bpoly (n ^ 2)).coeff k / (Nat.choose (n ^ 2 + n + k + 1) (n ^ 2 + 1) : ℚ)

/-- `ŷ_n` of (eq:critical-row): the `(n + 2)`-th root of the bracket (the bracket is positive,
first conjunct of C101). -/
def critRowY (n : ℕ) : ℝ := (critRowBracket n : ℝ) ^ (1 / ((n : ℝ) + 2))

/-- `p̂_N(τ) = ψ^{[N]}(ŷ_N^{1 - τ}, 0)`: the second-difference data with the temperature scale
taken from the row `N²` (08:204-208). -/
def heatPNrow (N : ℕ) (τ : ℝ) : ℝ := truncatedPressure N (critRowY N ^ (1 - τ)) 0

/-- `D(d) = p(d) - 2p(2d) + p(3d)` (08:198), so that `secondDiff heatP d = D(d)/d²`. -/
def heatD (d : ℝ) : ℝ := heatP d - 2 * heatP (2 * d) + heatP (3 * d)

/-- `b_j = j D(1/j)` (08:226); C106 proves `b_j = j⁻¹ lim_N H_N(1/j)` for `j ≥ 4`. -/
def heatB (j : ℕ) : ℝ := (j : ℝ) * heatD (1 / (j : ℝ))

/-- `A_j = (j² b_j² - (j² - 1) b_{j-1} b_{j+1}) / ((j + 1) b_{j-1} b_{j+1} - j b_j²)`
(eq:heat-three-terms), for any sequence `b`. -/
def heatThree (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) ^ 2 * b j ^ 2 - ((j : ℝ) ^ 2 - 1) * (b (j - 1) * b (j + 1))) /
    (((j : ℝ) + 1) * (b (j - 1) * b (j + 1)) - (j : ℝ) * b j ^ 2)

/-- The indices `n ≥ n₀` at which `c` takes a new value: `n₀` itself and every `n > n₀` with
`c n ≠ c (n - 1)` ("omit consecutive repetitions"). -/
def newValueIdx (c : ℕ → ℝ) (n₀ : ℕ) : Set ℕ := {n | n₀ ≤ n ∧ (n = n₀ ∨ c n ≠ c (n - 1))}

/-- `C_k`, the `k`-th remaining term after the consecutive repetitions of `(c n)_{n ≥ n₀}` are
omitted (a junk value past the last term when only finitely many remain). -/
def dedupTerm (c : ℕ → ℝ) (n₀ k : ℕ) : ℝ := c (Nat.nth (· ∈ newValueIdx c n₀) k)

/-- The coefficient `ρ_k` of Mathlib's `GenContFract.euler`: `ρ₀ = d₁ = C₁ - C₀` and
`ρ_k = r_{k+1} = d_{k+1}/d_k` (`d_n = C_n - C_{n-1}`). -/
def eulerRatio (c : ℕ → ℝ) (n₀ k : ℕ) : ℝ :=
  if k = 0 then dedupTerm c n₀ 1 - dedupTerm c n₀ 0
  else (dedupTerm c n₀ (k + 1) - dedupTerm c n₀ k) / (dedupTerm c n₀ k - dedupTerm c n₀ (k - 1))

/-- The coefficient stream: infinite if infinitely many terms remain, otherwise `m` coefficients
when `m + 1` terms `C₀, …, C_m` remain (the fraction terminates; no coefficient if one term
remains). -/
def eulerCoeffs (c : ℕ → ℝ) (n₀ : ℕ) : Stream'.Seq ℝ :=
  open scoped Classical in
  ⟨fun k ↦ if (newValueIdx c n₀).Infinite ∨ k + 1 < (newValueIdx c n₀).ncard then
      some (eulerRatio c n₀ k) else none, by
    intro k hk
    dsimp only at hk ⊢
    have h : ¬ ((newValueIdx c n₀).Infinite ∨ k + 1 < (newValueIdx c n₀).ncard) := by
      intro h
      simp [h] at hk
    have h' : ¬ ((newValueIdx c n₀).Infinite ∨ k + 1 + 1 < (newValueIdx c n₀).ncard) := by
      rintro (h1 | h1)
      · exact h (Or.inl h1)
      · exact h (Or.inr (by omega))
    simp only [h', ite_false]⟩

/-- The generalized continued fraction (eq:critical-continued-fraction)
`C₀ + d₁/(1 - r₂/(1 + r₂ - r₃/(1 + r₃ - ⋯)))` built from `(c n)_{n ≥ n₀}`: Mathlib's
`GenContFract.euler h ρ = h + ρ₀/(1 - ρ₁/(1 + ρ₁ - ρ₂/(1 + ρ₂ - ⋯)))`. Its value is the limit of
its convergents `GenContFract.convs`, computed by the fundamental recurrences (so a vanishing
inner denominator does no harm). -/
def eulerCF (c : ℕ → ℝ) (n₀ : ℕ) : GenContFract ℝ :=
  GenContFract.euler (dedupTerm c n₀ 0) (eulerCoeffs c n₀)

end IsingGalois
