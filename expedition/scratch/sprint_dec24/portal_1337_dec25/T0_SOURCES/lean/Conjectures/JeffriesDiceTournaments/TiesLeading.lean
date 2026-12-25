import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Jeffries dice ties: leading behaviour of `Im Γt` on the reals

`real_analytic_leading`: a real-analytic `h` not eventually zero at `0` satisfies
`|h x - a x^m| ≤ B x^(m+1)` on `[0,r]` with `a ≠ 0`. `im_leading` applies this to
`x ↦ Im (f x)` for a complex-analytic `f`. These give the hypotheses of `laplace_leading`.
-/

open Complex Filter Topology Set

namespace JeffriesDiceTournaments.Ties

/-- Leading behaviour of a real-analytic function that is not identically zero near `0`. -/
theorem real_analytic_leading {h : ℝ → ℝ} (hh : AnalyticAt ℝ h 0) (hne : ¬ ∀ᶠ x in 𝓝 (0:ℝ), h x = 0) :
    ∃ (m : ℕ) (a B r : ℝ), a ≠ 0 ∧ 0 < r ∧ 0 ≤ B ∧
      ∀ x ∈ Icc (0:ℝ) r, |h x - a * x ^ m| ≤ B * x ^ (m + 1) := by
  obtain ⟨m, g, hg, hg0, hgeq⟩ := hh.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  obtain ⟨K, t, ht, hL⟩ := (hg.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨ε2, hε2, hε2eq⟩ := Metric.eventually_nhds_iff.mp hgeq
  refine ⟨m, g 0, K, min (ε / 2) (ε2 / 2), hg0, by positivity, K.coe_nonneg, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := hx.1
  have hxε : x < ε := by have := hx.2; have := min_le_left (ε/2) (ε2/2); linarith
  have hxε2 : dist x 0 < ε2 := by
    have := hx.2; have := min_le_right (ε/2) (ε2/2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]; linarith
  have h1 := hε2eq hxε2
  simp only [sub_zero, smul_eq_mul] at h1
  have hmem : x ∈ t := hεt (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx0]; exact hxε)
  have h0mem : (0:ℝ) ∈ t := hεt (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_zero]; exact hε)
  have hlip := hL.dist_le_mul x hmem 0 h0mem
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hx0] at hlip
  rw [h1]
  calc |x ^ m * g x - g 0 * x ^ m| = x ^ m * |g x - g 0| := by
        rw [← abs_of_nonneg (pow_nonneg hx0 m), ← abs_mul, abs_of_nonneg (pow_nonneg hx0 m)]; congr 1; ring
    _ ≤ x ^ m * (K * x) := mul_le_mul_of_nonneg_left hlip (pow_nonneg hx0 m)
    _ = K * x ^ (m + 1) := by ring

theorem analyticAt_im_real {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℝ (fun x : ℝ => (f (x : ℂ)).im) 0 := by
  have h1 : AnalyticAt ℝ f ((0:ℝ) : ℂ) := by simpa using hf.restrictScalars (𝕜 := ℝ)
  have h2 : AnalyticAt ℝ (fun x : ℝ => (x : ℂ)) 0 := Complex.ofRealCLM.analyticAt _
  have h3 : AnalyticAt ℝ (fun z : ℂ => z.im) (f ((0:ℝ):ℂ)) := Complex.imCLM.analyticAt _
  exact h3.comp_of_eq (h1.comp_of_eq h2 (by simp)) (by simp)

/-- Leading behaviour of `Im f` on the positive reals. -/
theorem im_leading {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hne : ¬ ∀ᶠ x : ℝ in 𝓝 0, (f (x : ℂ)).im = 0) :
    ∃ (m : ℕ) (a B r : ℝ), a ≠ 0 ∧ 0 < r ∧ 0 ≤ B ∧
      ∀ x ∈ Icc (0:ℝ) r, |(f (x : ℂ)).im - a * x ^ m| ≤ B * x ^ (m + 1) :=
  real_analytic_leading (analyticAt_im_real hf) hne

end JeffriesDiceTournaments.Ties
