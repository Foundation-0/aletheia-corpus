module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Barnard–Steinerberger Autocorrelation Constant (`C_{1c}`) — Problem Statement

For every nonnegative integrable function `f : ℝ → ℝ`, there exists `t ∈ [0, 1]` such that
`x ↦ f x * f (x + t)` is integrable and
`∫ x, f x * f (x + t) ≤ (2053835721 / 5000000000) * (∫ x, f x) ^ 2`.

This states the upper bound `C_{1c} ≤ 2053835721 / 5000000000 = 0.4107671442` for the
Barnard–Steinerberger autocorrelation constant.
-/

@[expose] public section

namespace AutocorrelationC1c

open MeasureTheory

/-- Rational upper bound `2053835721 / 5000000000 = 0.4107671442` for `C_{1c}`. -/
noncomputable def autocorrBound : ℝ := (2053835721 : ℝ) / (5000000000 : ℝ)

/-- Main theorem: for any nonnegative integrable `f : ℝ → ℝ`, some shift `t ∈ [0, 1]`
has integrable product `x ↦ f x * f (x + t)` and satisfies `∫ f(x) f(x + t) dx ≤ (2053835721 / 5000000000) (∫ f)^2`. -/
theorem autocorrelation_upper_bound (f : ℝ → ℝ)
    (hf_int : Integrable f)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun x : ℝ => f x * f (x + t)) ∧
      (∫ x : ℝ, f x * f (x + t)) ≤ autocorrBound * (∫ x : ℝ, f x) ^ 2 := by
  sorry

end AutocorrelationC1c
