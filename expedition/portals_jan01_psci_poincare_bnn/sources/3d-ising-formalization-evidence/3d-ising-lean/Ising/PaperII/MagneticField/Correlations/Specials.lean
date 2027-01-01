import Ising.PaperII.MagneticField.Correlations.Global

/-!
# Stage ExAP: special cases of Theorem field:global and the extension to every real field

Tex 734 and 743 of `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`
(inventory entries J54, J56).

* `exAP_zero_field`: at `h = 0`, (field:global-integral) reduces to (ons:regularized) and
  (field:global-series) reduces to (ons:series);
* `exAP_zero_coupling`: at `K = 0` all positive moments vanish and `ψ₃(0, h) = log(2 cosh h)`;
* `exAP_correction_bounds`, `exAP_large_field`: the correction
  `3K + log(2 cosh h) - ψ₃(K, h)` lies between `0` and `sech² h · (3K + log 2 - ψ₃(K))`, it
  tends to `0` as `|h| → ∞`, and `ψ₃(K, h) - (3K + |h|) → 0`;
* `exAP_specials`: the three statements of tex 734 in one theorem;
* `exAP_extension`: the route of tex 743 (the majorant at `h = 0`, field continuity and spin
  reversal, the omitted terms, the integral of the arithmetic kernel).
-/

open Filter Topology MeasureTheory Polynomial

set_option autoImplicit false

namespace Ising3D

/-! ### Zero field -/

/-- **Zero field, tex 734 (inventory entry J54).** For `K ≥ 0`, at `h = 0` the formula
(field:global-integral) is (ons:regularized),
`ψ₃(K) = 3K + log 2 - ∫_0^1 𝒦(K, u) du`, and (field:global-series) is (ons:series),
`ψ₃(K) = 3K + log 2 - Σ_{n ≥ 1} (d^n/n) Σ_{k=0}^{2n} y^k bal_{2^{9n}}(b_{n,k})`; the terms of
the two series agree, `(B_n(y)/n) d^n = (d^n/n) Σ_k y^k bal_{2^{9n}}(b_{n,k})`. -/
theorem exAP_zero_field (K : ℝ) (hK : 0 ≤ K) :
    (IntegrableOn (exAG_kernel K) (Set.Ioo 0 1) ∧
      isoPressure K = 3 * K + Real.log 2 - ∫ u in Set.Ioo (0 : ℝ) 1, exAG_kernel K u) ∧
    HasSum (fun n : ℕ ↦ aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) * exAE_d K ^ (n + 1))
      (3 * K + Real.log 2 - isoPressure K) ∧
    (∀ n : ℕ, aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) * exAE_d K ^ (n + 1) =
      exAE_d K ^ (n + 1) / (n + 1) * ∑ k ∈ Finset.range (2 * (n + 1) + 1),
        exAE_y K ^ k * (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ)) ∧
    HasSum (fun n : ℕ ↦ exAE_d K ^ (n + 1) / (n + 1) *
        ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
          (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ))
      (3 * K + Real.log 2 - isoPressure K) := by
  have h1 := exAP_global_integral K hK 0
  have h2 := exAP_global_series K hK 0
  simp only [Real.tanh_zero, abs_zero, Real.cosh_zero, mul_one, one_pow, div_one] at h1 h2
  have hiso : pressure (fun _ ↦ K) 0 = isoPressure K := rfl
  rw [hiso] at h1 h2
  have hterm : ∀ n : ℕ, aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) * exAE_d K ^ (n + 1) =
      exAE_d K ^ (n + 1) / (n + 1) * ∑ k ∈ Finset.range (2 * (n + 1) + 1),
        exAE_y K ^ k * (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ) := by
    intro n
    rw [exAF_inner_sum (n + 1) (by omega) (exAE_y K)]
    ring
  refine ⟨h1, h2, hterm, ?_⟩
  simpa only [hterm] using h2

/-! ### Zero coupling -/

/-- **Zero coupling, tex 734 (inventory entry J54).** At `K = 0` all positive moments vanish,
`M_n(0) = 0` for `n ≥ 1`, and the pressure is the independent-spin result
`ψ₃(0, h) = log(2 cosh h)` for every real `h`. -/
theorem exAP_zero_coupling :
    (∀ n : ℕ, 1 ≤ n → exAE_M n 0 = 0) ∧
    ∀ h : ℝ, pressure (fun _ ↦ 0) h = Real.log (2 * Real.cosh h) := by
  have hd : exAE_d 0 = 0 := by simp [exAE_d, exAE_y]
  refine ⟨fun n hn ↦ ?_, fun h ↦ ?_⟩
  · rw [exAG_M_eq 0 n hn, hd, zero_pow (by omega)]
    ring
  · have h1 := exAP_global_series 0 le_rfl h
    have h0 : (fun n : ℕ ↦ aeval (exAE_y 0) (exAE_B (n + 1)) / (n + 1) *
        (exAE_d 0 / Real.cosh h ^ 2) ^ (n + 1)) = fun _ ↦ 0 := by
      funext n
      rw [hd, zero_div, zero_pow (by omega), mul_zero]
    rw [h0] at h1
    have h2 := h1.unique hasSum_zero
    linarith

/-! ### Large fields -/

/-- **Bounds for the correction.** For `K ≥ 0` and every real `h`, the correction
`3K + log(2 cosh h) - ψ₃(K, h)` of Theorem field:global lies between `0` and
`sech² h · (3K + log 2 - ψ₃(K))`. -/
theorem exAP_correction_bounds (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    0 ≤ 3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h ∧
    3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h ≤
      1 / Real.cosh h ^ 2 * (3 * K + Real.log 2 - isoPressure K) := by
  have hx := exAP_sech_sq_mem h
  have h1 := exAP_global_series K hK h
  have h2 := (exAP_zero_field K hK).2.1.mul_left (1 / Real.cosh h ^ 2)
  refine ⟨h1.nonneg fun n ↦ exAP_series_term_nonneg K hK h n, hasSum_le (fun n ↦ ?_) h1 h2⟩
  have hB : 0 ≤ aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) * exAE_d K ^ (n + 1) := by
    have := exAP_series_term_nonneg K hK 0 n
    simpa only [Real.cosh_zero, one_pow, div_one] using this
  have hpow : (1 / Real.cosh h ^ 2) ^ (n + 1) ≤ 1 / Real.cosh h ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hx.1.le (pow_le_one₀ hx.1.le hx.2)
  calc aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) * (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)
      = aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) * exAE_d K ^ (n + 1) *
          (1 / Real.cosh h ^ 2) ^ (n + 1) := by
        rw [exAP_dx_pow]
        ring
    _ ≤ aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) * exAE_d K ^ (n + 1) *
          (1 / Real.cosh h ^ 2) := mul_le_mul_of_nonneg_left hpow hB
    _ = 1 / Real.cosh h ^ 2 *
          (aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) * exAE_d K ^ (n + 1)) := by ring

/-- `cosh h ≥ (|h| + 1)/2` for every real `h`. -/
theorem exAP_cosh_ge (h : ℝ) : (|h| + 1) / 2 ≤ Real.cosh h := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have h1 := Real.add_one_le_exp |h|
  have h2 := Real.exp_pos (-|h|)
  linarith

/-- `|h| → ∞` along the cocompact filter of `ℝ` (the filter of `|h| → ∞`). -/
theorem exAP_abs_tendsto_cocompact : Tendsto (fun h : ℝ ↦ |h|) (cocompact ℝ) atTop :=
  (tendsto_norm_cocompact_atTop (E := ℝ)).congr fun h ↦ Real.norm_eq_abs h

/-- `sech² h → 0` as `|h| → ∞`. -/
theorem exAP_sech_sq_tendsto_cocompact :
    Tendsto (fun h : ℝ ↦ 1 / Real.cosh h ^ 2) (cocompact ℝ) (𝓝 0) := by
  have habs := exAP_abs_tendsto_cocompact
  have h1 : Tendsto (fun h : ℝ ↦ 2 / (|h| + 1)) (cocompact ℝ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 habs)
  refine squeeze_zero (fun h ↦ (exAP_sech_sq_mem h).1.le) (fun h ↦ ?_) h1
  have hc := exAP_cosh_ge h
  have hpos : 0 < |h| + 1 := by positivity
  have hc1 : 1 ≤ Real.cosh h := Real.one_le_cosh h
  calc 1 / Real.cosh h ^ 2 ≤ 1 / Real.cosh h := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
    _ ≤ 1 / ((|h| + 1) / 2) := one_div_le_one_div_of_le (by positivity) hc
    _ = 2 / (|h| + 1) := by field_simp

/-- `0 ≤ log(2 cosh h) - |h| ≤ e^{-2|h|}` for every real `h`. -/
theorem exAP_log_two_cosh_bounds (h : ℝ) :
    0 ≤ Real.log (2 * Real.cosh h) - |h| ∧
      Real.log (2 * Real.cosh h) - |h| ≤ Real.exp (-(2 * |h|)) := by
  have he : 2 * Real.cosh h = Real.exp |h| * (1 + Real.exp (-(2 * |h|))) := by
    rw [← Real.cosh_abs, Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
    ring_nf
  have hpos : 0 < Real.exp (-(2 * |h|)) := Real.exp_pos _
  rw [he, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, add_sub_cancel_left]
  exact ⟨Real.log_nonneg (by linarith),
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)⟩

/-- **Large fields, tex 734 (inventory entry J54).** For `K ≥ 0`, as `|h| → ∞` the correction
`3K + log(2 cosh h) - ψ₃(K, h)` tends to zero and the pressure approaches `3K + |h|`:
`ψ₃(K, h) - (3K + |h|) → 0`. -/
theorem exAP_large_field (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun h : ℝ ↦ 3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h)
      (cocompact ℝ) (𝓝 0) ∧
    Tendsto (fun h : ℝ ↦ pressure (fun _ ↦ K) h - (3 * K + |h|)) (cocompact ℝ) (𝓝 0) := by
  have hcorr : Tendsto (fun h : ℝ ↦ 3 * K + Real.log (2 * Real.cosh h) -
      pressure (fun _ ↦ K) h) (cocompact ℝ) (𝓝 0) := by
    have h1 := exAP_sech_sq_tendsto_cocompact.mul_const (3 * K + Real.log 2 - isoPressure K)
    rw [zero_mul] at h1
    exact squeeze_zero (fun h ↦ (exAP_correction_bounds K hK h).1)
      (fun h ↦ (exAP_correction_bounds K hK h).2) h1
  refine ⟨hcorr, ?_⟩
  have habs := exAP_abs_tendsto_cocompact
  have hexp : Tendsto (fun h : ℝ ↦ Real.exp (-(2 * |h|))) (cocompact ℝ) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (habs.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  have hlog : Tendsto (fun h : ℝ ↦ Real.log (2 * Real.cosh h) - |h|) (cocompact ℝ) (𝓝 0) :=
    squeeze_zero (fun h ↦ (exAP_log_two_cosh_bounds h).1)
      (fun h ↦ (exAP_log_two_cosh_bounds h).2) hexp
  have := hlog.sub hcorr
  rw [sub_zero] at this
  refine this.congr fun h ↦ ?_
  ring

/-- **The special cases of Theorem field:global, tex 734 (inventory entry J54).**

* `h = 0`: for `K ≥ 0`, (field:global-integral) is (ons:regularized) and (field:global-series)
  is (ons:series);
* `K = 0`: all positive moments vanish and `ψ₃(0, h) = log(2 cosh h)`;
* `|h| → ∞`: for `K ≥ 0` the correction tends to zero and `ψ₃(K, h) - (3K + |h|) → 0`.

(The last sentence of tex 734, that the uniform bound does not preclude a cusp, is not an
assertion; the cusp itself is `exAP_not_differentiable`.) -/
theorem exAP_specials :
    (∀ K : ℝ, 0 ≤ K →
      (IntegrableOn (exAG_kernel K) (Set.Ioo 0 1) ∧
        isoPressure K = 3 * K + Real.log 2 - ∫ u in Set.Ioo (0 : ℝ) 1, exAG_kernel K u) ∧
      HasSum (fun n : ℕ ↦ exAE_d K ^ (n + 1) / (n + 1) *
          ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
            (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ))
        (3 * K + Real.log 2 - isoPressure K)) ∧
    ((∀ n : ℕ, 1 ≤ n → exAE_M n 0 = 0) ∧
      ∀ h : ℝ, pressure (fun _ ↦ 0) h = Real.log (2 * Real.cosh h)) ∧
    (∀ K : ℝ, 0 ≤ K →
      Tendsto (fun h : ℝ ↦ 3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h)
        (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun h : ℝ ↦ pressure (fun _ ↦ K) h - (3 * K + |h|)) (cocompact ℝ) (𝓝 0)) :=
  ⟨fun K hK ↦ ⟨(exAP_zero_field K hK).1, (exAP_zero_field K hK).2.2.2⟩, exAP_zero_coupling,
    fun K hK ↦ exAP_large_field K hK⟩

/-! ### The extension to every real field -/

/-- **The route of tex 743 (inventory entry J56).** For `K ≥ 0`:

* for `h > 0`, expanding the logarithm in (ons:field-pressure) gives (field:global-series);
* the moment bound gives an absolutely summable majorant also at `h = 0`: the `n`-th term is
  at most `½ M_n(K)/n` for every real `h`, and `Σ_n ½ M_n(K)/n < ∞`;
* the pressure is continuous in the field and invariant under spin reversal `h ↦ -h`, which
  extends the formula to every real field (`exAP_global_series`);
* the omitted terms are `½ Σ_{n > R} M_n x^n/n ≤ √(π/R)`, `x = sech² h`;
* the integral form follows by integrating the arithmetic kernel against `dx/x` on
  `(0, sech² h)`. -/
theorem exAP_extension (K : ℝ) (hK : 0 ≤ K) :
    (∀ h : ℝ, 0 < h →
      pressure (fun _ ↦ K) h = 3 * K + Real.log (2 * Real.cosh h) +
        1 / 2 * ∫ t, Real.log (1 - t * (1 / Real.cosh h ^ 2)) ∂(exAG_nu K) ∧
      HasSum (fun n : ℕ ↦ aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
          (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))
        (3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h)) ∧
    ((∀ (h : ℝ) (n : ℕ), |aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
        (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)| ≤ 1 / 2 * (exAE_M (n + 1) K / (n + 1))) ∧
      Summable fun n : ℕ ↦ 1 / 2 * (exAE_M (n + 1) K / (n + 1))) ∧
    (Continuous (fun h : ℝ ↦ pressure (fun _ ↦ K) h) ∧
      ∀ h : ℝ, pressure (fun _ ↦ K) (-h) = pressure (fun _ ↦ K) h) ∧
    (∀ h : ℝ, HasSum (fun n : ℕ ↦ aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
        (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))
      (3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h)) ∧
    (∀ R : ℕ, 1 ≤ R → ∀ h : ℝ,
      exAP_psiSeries R K h - pressure (fun _ ↦ K) h = 1 / 2 * ∑' n : ℕ,
        exAE_M (n + R + 1) K * (1 / Real.cosh h ^ 2) ^ (n + R + 1) / ((n + R + 1 : ℕ) : ℝ) ∧
      1 / 2 * ∑' n : ℕ, exAE_M (n + R + 1) K * (1 / Real.cosh h ^ 2) ^ (n + R + 1) /
        ((n + R + 1 : ℕ) : ℝ) ≤ Real.sqrt (Real.pi / R)) ∧
    (∀ h : ℝ, IntegrableOn (fun x : ℝ ↦ exAF_Aiso (exAE_y K) (exAE_d K * x) / x)
        (Set.Ioo 0 (1 / Real.cosh h ^ 2)) ∧
      ∫ x in Set.Ioo (0 : ℝ) (1 / Real.cosh h ^ 2),
          exAF_Aiso (exAE_y K) (exAE_d K * x) / x =
        3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h) := by
  refine ⟨fun h _ ↦ ⟨exAP_pressure_eq K hK h, exAP_global_series K hK h⟩, ⟨fun h n ↦ ?_, ?_⟩,
    ⟨(exAG_pressure_lipschitz K).continuous, fun h ↦ pressure_neg_field _ h⟩,
    fun h ↦ exAP_global_series K hK h,
    fun R hR h ↦ (exAP_omitted_terms R hR K hK h).2,
    fun h ↦ exAP_global_kernel_integral K hK h⟩
  · have hx := exAP_sech_sq_mem h
    rw [abs_of_nonneg (exAP_series_term_nonneg K hK h n), exAP_series_term K hK h n,
      exAG_moment_eq K hK]
    have hM := exAP_M_nonneg K hK (n + 1)
    have hpow : (1 / Real.cosh h ^ 2) ^ (n + 1) ≤ 1 := pow_le_one₀ hx.1.le hx.2
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have : exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1) / ((n : ℝ) + 1) ≤
        exAE_M (n + 1) K / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right hM hpow) hn.le
    linarith
  · have h := (exAP_summable_moment_div K hK).mul_left (1 / 2)
    simpa only [exAG_moment_eq K hK] using h

end Ising3D
