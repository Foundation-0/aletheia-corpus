import Ising.Shared.DifferentialEquations.Frobenius.Definitions

/-!
# Comparison of a leading term with a power (stages H1.4–H1.5, analytic cores)

Two statements about a function `f` on a right neighbourhood of `0` with
`f(s) / (s^μ log^k s) → c ≠ 0`:

* if also `f(s) / s^θ → A ≠ 0`, then `μ = θ`;
* `log f(s) / log(1/s) → -μ` (recall `Real.log x = Real.log |x|`).
-/

open Polynomial Filter Topology

namespace Ising3D

/-- `log (log s) / log s → 0` as `s → 0⁺` (recall `Real.log x = Real.log |x|`). -/
theorem frob_compare_tendsto_log_log_div_log :
    Tendsto (fun s ↦ Real.log (Real.log s) / Real.log s) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hneg : Tendsto (fun s ↦ -Real.log s) (𝓝[>] 0) atTop :=
    tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
  have h := (h0.comp hneg).neg
  rw [neg_zero] at h
  refine h.congr fun s ↦ ?_
  simp [Real.log_neg_eq_log, div_neg]

/-- The content of H1.5, stated before H1.4 (which is derived from it by uniqueness of
limits): if `f(s) / (s^μ log^k s) → c ≠ 0` as `s → 0⁺`, then `log f(s) / log(1/s) → -μ`. -/
theorem frob_compare_log_div_log {f : ℝ → ℝ} {μ c : ℝ} {k : ℕ} (hc : c ≠ 0)
    (h1 : Tendsto (fun s ↦ f s / (s ^ μ * Real.log s ^ k)) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun s ↦ Real.log (f s) / Real.log (1 / s)) (𝓝[>] 0) (𝓝 (-μ)) := by
  have hinv : Tendsto (fun s ↦ (Real.log s)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot
  have hlogρ : Tendsto (fun s ↦ Real.log (f s / (s ^ μ * Real.log s ^ k)) / Real.log s)
      (𝓝[>] 0) (𝓝 0) := by
    simpa [div_eq_mul_inv] using (h1.log hc).mul hinv
  have hlim := ((hlogρ.add_const μ).add
    (frob_compare_tendsto_log_log_div_log.const_mul (k : ℝ))).neg
  rw [show -(0 + μ + (k : ℝ) * 0) = -μ by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [h1.eventually_ne hc, Ioo_mem_nhdsGT one_pos] with s hs hs1
  obtain ⟨hs0, hs1⟩ := hs1
  have hlog : Real.log s ≠ 0 := (Real.log_neg hs0 hs1).ne
  have hpow : s ^ μ ≠ 0 := (Real.rpow_pos_of_pos hs0 μ).ne'
  have hden : s ^ μ * Real.log s ^ k ≠ 0 := mul_ne_zero hpow (pow_ne_zero _ hlog)
  have hf : f s = f s / (s ^ μ * Real.log s ^ k) * (s ^ μ * Real.log s ^ k) := by
    field_simp
  conv_rhs => rw [hf]
  rw [Real.log_mul hs hden, Real.log_mul hpow (pow_ne_zero _ hlog), Real.log_rpow hs0,
    Real.log_pow, one_div, Real.log_inv]
  field_simp
  ring

/-- **H1.4 (core).** If `f(s) / (s^μ log^k s) → c ≠ 0` and `f(s) / s^θ → A ≠ 0` as `s → 0⁺`,
then `μ = θ`. -/
theorem frob_exponent_eq_of_tendsto {f : ℝ → ℝ} {μ θ c A : ℝ} {k : ℕ} (hc : c ≠ 0)
    (hA : A ≠ 0)
    (h1 : Tendsto (fun s ↦ f s / (s ^ μ * Real.log s ^ k)) (𝓝[>] 0) (𝓝 c))
    (h2 : Tendsto (fun s ↦ f s / s ^ θ) (𝓝[>] 0) (𝓝 A)) : μ = θ := by
  have h2' : Tendsto (fun s ↦ f s / (s ^ θ * Real.log s ^ 0)) (𝓝[>] 0) (𝓝 A) := by
    simpa using h2
  have h := tendsto_nhds_unique (frob_compare_log_div_log hc h1)
    (frob_compare_log_div_log hA h2')
  linarith

/-- **H1.5 (core).** If `f(s) / (s^μ log^k s) → c ≠ 0` as `s → 0⁺`, then
`log f(s) / log(1/s) → -μ`. -/
theorem frob_tendsto_log_div_log_of_lead {f : ℝ → ℝ} {μ c : ℝ} {k : ℕ} (hc : c ≠ 0)
    (h1 : Tendsto (fun s ↦ f s / (s ^ μ * Real.log s ^ k)) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun s ↦ Real.log (f s) / Real.log (1 / s)) (𝓝[>] 0) (𝓝 (-μ)) := by
  exact frob_compare_log_div_log hc h1

end Ising3D
