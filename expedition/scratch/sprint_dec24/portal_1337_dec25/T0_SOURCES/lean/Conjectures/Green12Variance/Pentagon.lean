import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A pointwise inequality on the pentagon

For real numbers `h₀,…,h₄ ≥ -1`, put `vᵢ = hᵢ h_{i+2}` (indices modulo five).  The terms
of degrees four and five in `∏ (1 + hᵢ)` satisfy
`∑ vᵢ v_{i+1} + ∏ hᵢ ≥ -(√3/2) ∑ vᵢ²`.

This is the pointwise step of the low-moment bound for the ten-vertex Möbius ladder in
`results/green-12-abelian-mobius-ladder/VARIANCE.md`.
-/

namespace Green12Variance

/-- The path on five vertices has least adjacency eigenvalue `-√3`. -/
theorem path_five (v0 v1 v2 v3 v4 : ℝ) :
    -(Real.sqrt 3 / 2) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2) ≤
      v0 * v1 + v1 * v2 + v2 * v3 + v3 * v4 := by
  set r := Real.sqrt 3 with hrdef
  have hr : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have key : r / 2 * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2) +
      (v0 * v1 + v1 * v2 + v2 * v3 + v3 * v4) =
      r / 2 * (v0 + r / 3 * v1) ^ 2 + r / 3 * (v1 + r / 2 * v2) ^ 2 +
        r / 4 * (v2 + 2 * r / 3 * v3) ^ 2 + r / 6 * (v3 + r * v4) ^ 2 := by
    linear_combination
      (-(2 * r * v1 ^ 2 + 3 * r * v2 ^ 2 + 4 * r * v3 ^ 2 + 6 * r * v4 ^ 2 + 12 * v0 * v1 +
        12 * v1 * v2 + 12 * v2 * v3 + 12 * v3 * v4) / 36) * hr
  have h1 : 0 ≤ r / 2 * (v0 + r / 3 * v1) ^ 2 + r / 3 * (v1 + r / 2 * v2) ^ 2 +
        r / 4 * (v2 + 2 * r / 3 * v3) ^ 2 + r / 6 * (v3 + r * v4) ^ 2 := by positivity
  nlinarith [key, h1]

/-- The five-cycle has least adjacency eigenvalue `-(1+√5)/2 > -√3`. -/
theorem cycle_five (v0 v1 v2 v3 v4 : ℝ) :
    -(Real.sqrt 3 / 2) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2) ≤
      v0 * v1 + v1 * v2 + v2 * v3 + v3 * v4 + v4 * v0 := by
  have hs : (17 : ℝ) / 10 ≤ Real.sqrt 3 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hsq : 0 ≤ v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2 := by positivity
  have key : 0 ≤ (17 / 20 : ℝ) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2) +
      (v0 * v1 + v1 * v2 + v2 * v3 + v3 * v4 + v4 * v0) := by
    nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 20)
        (sq_nonneg (v0 + 10 / 17 * v1 + 10 / 17 * v4)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 189 / 340)
        (sq_nonneg (v1 + 170 / 189 * v2 - 100 / 189 * v4)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 1513 / 3780)
        (sq_nonneg (v2 + 1890 / 1513 * v3 + 1000 / 1513 * v4)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 6821 / 30260)
        (sq_nonneg (v3 + 270 / 359 * v4)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 703 / 7180) (sq_nonneg v4)]
  nlinarith [mul_le_mul_of_nonneg_right hs hsq]

/-- The pointwise pentagon inequality, in the case where one of the factors is `≤ 0` and the
total product is negative.  Here the factor is `h4`. -/
theorem pentagon_core (h0 h1 h2 h3 h4 : ℝ) (hb4 : -1 ≤ h4) (hneg : h4 ≤ 0)
    (hprod : h0 * h1 * h2 * h3 * h4 < 0) :
    -(Real.sqrt 3 / 2) *
        ((h0 * h2) ^ 2 + (h1 * h3) ^ 2 + (h2 * h4) ^ 2 + (h3 * h0) ^ 2 + (h4 * h1) ^ 2) ≤
      (h0 * h2) * (h1 * h3) + (h1 * h3) * (h2 * h4) + (h2 * h4) * (h3 * h0) +
        (h3 * h0) * (h4 * h1) + (h4 * h1) * (h0 * h2) + h0 * h1 * h2 * h3 * h4 := by
  have hq : 0 < h0 * h1 * h2 * h3 := by
    by_contra hcon
    rw [not_lt] at hcon
    have : 0 ≤ h0 * h1 * h2 * h3 * h4 := mul_nonneg_of_nonpos_of_nonpos hcon hneg
    linarith
  have hp := path_five (h1 * h3) (h2 * h4) (h3 * h0) (h4 * h1) (h0 * h2)
  have h5 : 0 ≤ (h0 * h1 * h2 * h3) * (1 + h4) := mul_nonneg hq.le (by linarith)
  nlinarith [hp, h5]

/-- **Pentagon inequality.** -/
theorem pentagon (h0 h1 h2 h3 h4 : ℝ) (b0 : -1 ≤ h0) (b1 : -1 ≤ h1) (b2 : -1 ≤ h2)
    (b3 : -1 ≤ h3) (b4 : -1 ≤ h4) :
    -(Real.sqrt 3 / 2) *
        ((h0 * h2) ^ 2 + (h1 * h3) ^ 2 + (h2 * h4) ^ 2 + (h3 * h0) ^ 2 + (h4 * h1) ^ 2) ≤
      (h0 * h2) * (h1 * h3) + (h1 * h3) * (h2 * h4) + (h2 * h4) * (h3 * h0) +
        (h3 * h0) * (h4 * h1) + (h4 * h1) * (h0 * h2) + h0 * h1 * h2 * h3 * h4 := by
  by_cases hp : 0 ≤ h0 * h1 * h2 * h3 * h4
  · have hc := cycle_five (h0 * h2) (h1 * h3) (h2 * h4) (h3 * h0) (h4 * h1)
    nlinarith [hc, hp]
  · rw [not_le] at hp
    -- some factor is negative
    by_cases n4 : h4 ≤ 0
    · exact pentagon_core h0 h1 h2 h3 h4 b4 n4 hp
    by_cases n3 : h3 ≤ 0
    · have := pentagon_core h4 h0 h1 h2 h3 b3 n3 (by nlinarith [hp])
      nlinarith [this]
    by_cases n2 : h2 ≤ 0
    · have := pentagon_core h3 h4 h0 h1 h2 b2 n2 (by nlinarith [hp])
      nlinarith [this]
    by_cases n1 : h1 ≤ 0
    · have := pentagon_core h2 h3 h4 h0 h1 b1 n1 (by nlinarith [hp])
      nlinarith [this]
    by_cases n0 : h0 ≤ 0
    · have := pentagon_core h1 h2 h3 h4 h0 b0 n0 (by nlinarith [hp])
      nlinarith [this]
    rw [not_le] at n0 n1 n2 n3 n4
    have : 0 < h0 * h1 * h2 * h3 * h4 := by positivity
    linarith

end Green12Variance
