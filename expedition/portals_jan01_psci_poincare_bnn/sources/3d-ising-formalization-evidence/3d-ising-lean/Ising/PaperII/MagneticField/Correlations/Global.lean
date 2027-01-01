import Ising.PaperII.MagneticField.Correlations.Definitions
import Ising.PaperII.Moments.Recovery.Main

/-!
# Stage ExAP: Theorem field:global (global pressure in a magnetic field)

Tex 704-732 and 743 of `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`
(inventory entries J53, J56) and the instance for `ν_K` of the positivity argument of
tex 3973-3977 (J112).

For every `K ≥ 0` and every real `h`, with `y = e^{-4K}`, `d = (1 - y)/4`, `x = sech² h`:

* `exAP_global_series`: (field:global-series),
  `ψ₃(K, h) = 3K + log(2 cosh h) - Σ_{n ≥ 1} (B_n(y)/n) (d x)^n`;
* `exAP_global_integral`: (field:global-integral),
  `ψ₃(K, h) = 3K + log(2 cosh h) - ∫_{|tanh h|}^1 𝒦(K, u) du`;
* `exAP_global_kernel_integral`: the same correction as the integral of the arithmetic kernel
  `A_iso(y, d x')` against `dx'/x'` over `(0, sech² h)` (tex 743);
* `exAP_global_product`: (field:global-product),
  `exp ψ₃(K, h) = 2 e^{3K} cosh h ∏_{n ≥ 1} [1 - A_n(y) (d x)^n]`;
* `exAP_factor_bounds`, `exAP_summable_abs_log`, `exAP_summable_abs_series`: the factors lie in
  `[1/2, 1]` and the logarithmic sums converge absolutely;
* `exAP_series_tail`, `exAP_product_tail`: (field:tail) for both truncations;
* `exAP_product_instance`: the statements of tex 3973-3977 for `c_n = d^n A_n(y)`;
* `exAP_field_global`: Theorem field:global, all clauses.

The proofs combine (ons:field-pressure) for every real field (`exAG_field_pressure_all`, stage
ExAG) with the generic analysis of moment sequences of stage ExAB, applied to `ν_K`.
-/

open Filter Topology MeasureTheory Polynomial

set_option autoImplicit false

namespace Ising3D

/-- (ons:field-pressure) for every real field, with the integrand written `log(1 - λ x)`,
`x = sech² h`: `ψ₃(K, h) = 3K + log(2 cosh h) + ½ ∫ log(1 - λ sech² h) dν_K(λ)`. -/
theorem exAP_pressure_eq (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    pressure (fun _ ↦ K) h = 3 * K + Real.log (2 * Real.cosh h) +
      1 / 2 * ∫ t, Real.log (1 - t * (1 / Real.cosh h ^ 2)) ∂(exAG_nu K) := by
  have h2 := (exAG_field_pressure_all K hK h).2
  have e : (fun t : ℝ ↦ Real.log (1 - t / Real.cosh h ^ 2)) =
      fun t ↦ Real.log (1 - t * (1 / Real.cosh h ^ 2)) := by
    funext t
    rw [mul_one_div]
  rw [e] at h2
  exact h2

/-- **(field:global-series), tex 709-712.** For `K ≥ 0` and every real `h`:
`ψ₃(K, h) = 3K + log(2 cosh h) - Σ_{n ≥ 1} (B_n(y)/n) (d(K) sech² h)^n`, as a convergent
series (`HasSum`; the index `n ≥ 1` is written `n + 1`). -/
theorem exAP_global_series (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    HasSum (fun n : ℕ ↦ aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
        (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))
      (3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h) := by
  have hx := exAP_sech_sq_mem h
  have h1 := ((exAB_log_expansion_of_tail (exAG_nu K) (exAG_nu_support K)
    (exAP_htail K hK)).2 _ hx.1.le hx.2).2.mul_left (1 / 2)
  have e : (fun n : ℕ ↦ aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
      (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)) = fun n : ℕ ↦ 1 / 2 *
        (exAB_moment (exAG_nu K) (n + 1) * (1 / Real.cosh h ^ 2) ^ (n + 1) / (n + 1)) :=
    funext fun n ↦ exAP_series_term K hK h n
  rw [e, exAP_pressure_eq K hK h]
  convert h1 using 1
  ring

/-- The terms of (field:global-series) are nonnegative, for `K ≥ 0`. -/
theorem exAP_series_term_nonneg (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (n : ℕ) :
    0 ≤ aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
      (exAE_d K / Real.cosh h ^ 2) ^ (n + 1) := by
  rw [exAP_series_term K hK h n]
  have h1 := exAB_moment_nonneg (exAG_nu K) (exAG_nu_support K) (n + 1)
  have h2 := (exAP_sech_sq_mem h).1
  positivity

/-- The series (field:global-series) converges absolutely, for `K ≥ 0` and every real `h`. -/
theorem exAP_summable_abs_series (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    Summable fun n : ℕ ↦ |aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
      (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)| := by
  refine (exAP_global_series K hK h).summable.congr fun n ↦ ?_
  rw [abs_of_nonneg (exAP_series_term_nonneg K hK h n)]

/-- The regularized kernel of (ons:regularized-kernel) is the regularized kernel of the moment
sequence of `ν_K` (stage ExAB), for `K ≥ 0`. -/
theorem exAP_kernel_eq (K : ℝ) (hK : 0 ≤ K) : exAG_kernel K = exAB_regKernel (exAG_nu K) := by
  rw [exAG_kernel_eq]
  exact funext (exAG_kernelB_eq K hK)

/-- **(field:global-integral), tex 705-708.** For `K ≥ 0` and every real `h`, the regularized
kernel `𝒦(K, ·)` is integrable on `(|tanh h|, 1)` and
`ψ₃(K, h) = 3K + log(2 cosh h) - ∫_{|tanh h|}^1 𝒦(K, u) du`. -/
theorem exAP_global_integral (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    IntegrableOn (exAG_kernel K) (Set.Ioo |Real.tanh h| 1) ∧
      pressure (fun _ ↦ K) h = 3 * K + Real.log (2 * Real.cosh h) -
        ∫ u in Set.Ioo |Real.tanh h| 1, exAG_kernel K u := by
  have hu := exAP_abs_tanh_mem h
  have hS := exAP_summable_moment_pow_div K hK h
  rw [← exAP_one_sub_abs_tanh_sq] at hS
  have h1 := exAB_regKernel_integral (exAG_nu K) (exAG_nu_support K) |Real.tanh h| hu.1
    hu.2.le hS
  rw [exAP_kernel_eq K hK]
  refine ⟨h1.1, ?_⟩
  have h2 := exAP_global_series K hK h
  have h3 := h1.2
  rw [exAP_one_sub_abs_tanh_sq] at h3
  have e : (fun n : ℕ ↦ aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
      (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)) = fun n : ℕ ↦ 1 / 2 *
        (exAB_moment (exAG_nu K) (n + 1) * (1 / Real.cosh h ^ 2) ^ (n + 1) / (n + 1)) :=
    funext fun n ↦ exAP_series_term K hK h n
  rw [e] at h2
  rw [← h2.unique h3]
  ring

/-- **The integral form through the arithmetic kernel, tex 743.** For `K ≥ 0` and every real
`h`: "the integral follows by integrating the arithmetic generating kernel in
(ons:kernel-resolvent) from `0` to `x` against `dx/x`", i.e. `x' ↦ A_iso(y, d x')/x'` is
integrable on `(0, sech² h)` and its integral is the correction
`3K + log(2 cosh h) - ψ₃(K, h)`. (The change of variable `x' = 1 - u²` then gives
`exAP_global_integral`.) -/
theorem exAP_global_kernel_integral (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    IntegrableOn (fun x : ℝ ↦ exAF_Aiso (exAE_y K) (exAE_d K * x) / x)
        (Set.Ioo 0 (1 / Real.cosh h ^ 2)) ∧
      ∫ x in Set.Ioo (0 : ℝ) (1 / Real.cosh h ^ 2),
          exAF_Aiso (exAE_y K) (exAE_d K * x) / x =
        3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h := by
  have hx := exAP_sech_sq_mem h
  have h1 := exAB_kernel_integral (exAG_nu K) (exAG_nu_support K) _ hx.1.le
    (exAP_summable_moment_pow_div K hK h)
  have e : (fun x : ℝ ↦ exAF_Aiso (exAE_y K) (exAE_d K * x) / x) =
      fun x : ℝ ↦ exAB_kernel (exAG_nu K) x / x := by
    funext x
    rw [exAG_Aiso_eq, exAG_AisoB_eq K hK x]
  rw [e]
  refine ⟨h1.1, ?_⟩
  have h2 := exAP_global_series K hK h
  have e2 : (fun n : ℕ ↦ aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
      (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)) = fun n : ℕ ↦ 1 / 2 *
        (exAB_moment (exAG_nu K) (n + 1) * (1 / Real.cosh h ^ 2) ^ (n + 1) / (n + 1)) :=
    funext fun n ↦ exAP_series_term K hK h n
  rw [e2] at h2
  exact h1.2.unique h2

/-! ### The product -/

/-- The partial products of (field:global-product) in terms of `c_n = d^n A_n(y)` and
`x = sech² h`. -/
theorem exAP_prod_eq (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (R : ℕ) :
    ∏ n ∈ Finset.range R,
        (1 - aeval (exAE_y K) (exAE_A (n + 1)) * (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)) =
      ∏ n ∈ Finset.range R,
        (1 - exAB_c (exAB_b (exAG_nu K)) (n + 1) * (1 / Real.cosh h ^ 2) ^ (n + 1)) :=
  Finset.prod_congr rfl fun n _ ↦ by rw [exAP_factor_eq K hK h (n + 1) (by omega)]

/-- The partial sums of the logarithms of the factors of (field:global-product) in terms of
`c_n = d^n A_n(y)` and `x = sech² h`. -/
theorem exAP_sum_log_eq (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (R : ℕ) :
    ∑ n ∈ Finset.range R, Real.log
        (1 - aeval (exAE_y K) (exAE_A (n + 1)) * (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)) =
      ∑ n ∈ Finset.range R, Real.log
        (1 - exAB_c (exAB_b (exAG_nu K)) (n + 1) * (1 / Real.cosh h ^ 2) ^ (n + 1)) :=
  Finset.sum_congr rfl fun n _ ↦ by rw [exAP_factor_eq K hK h (n + 1) (by omega)]

/-- **(field:global-product), tex 714-715.** For `K ≥ 0` and every real `h`:
`exp ψ₃(K, h) = 2 e^{3K} cosh h ∏_{n ≥ 1} [1 - A_n(y) (d sech² h)^n]`, as the limit of the
partial products (the factors are positive and the logarithms absolutely summable:
`exAP_factor_bounds`, `exAP_summable_abs_log`). -/
theorem exAP_global_product (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    Tendsto (fun R : ℕ ↦ 2 * Real.exp (3 * K) * Real.cosh h *
        ∏ n ∈ Finset.range R,
          (1 - aeval (exAE_y K) (exAE_A (n + 1)) * (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)))
      atTop (𝓝 (Real.exp (pressure (fun _ ↦ K) h))) := by
  have hx := exAP_sech_sq_mem h
  have h1 := (exAB_product_tendsto_integral (exAG_nu K) (exAG_nu_support K) _ hx.1.le hx.2
    (exAP_summable_moment_pow_div K hK h)).const_mul (2 * Real.exp (3 * K) * Real.cosh h)
  have hc : 0 < Real.cosh h := Real.cosh_pos h
  have e : Real.exp (pressure (fun _ ↦ K) h) = 2 * Real.exp (3 * K) * Real.cosh h *
      Real.exp (1 / 2 * ∫ t, Real.log (1 - t * (1 / Real.cosh h ^ 2)) ∂(exAG_nu K)) := by
    rw [exAP_pressure_eq K hK h, Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
    ring
  rw [e]
  simpa only [exAP_prod_eq K hK h] using h1

/-- **Positivity of the factors, tex 720 and 3976.** For `K ≥ 0`, every real `h` and `n ≥ 1`:
`0 ≤ A_n(y) (d sech² h)^n ≤ 1/2`, so the factor `1 - A_n(y) (d sech² h)^n` is at least `1/2`;
in particular it is positive. -/
theorem exAP_factor_bounds (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ aeval (exAE_y K) (exAE_A n) * (exAE_d K / Real.cosh h ^ 2) ^ n ∧
      1 / 2 ≤ 1 - aeval (exAE_y K) (exAE_A n) * (exAE_d K / Real.cosh h ^ 2) ^ n ∧
      0 < 1 - aeval (exAE_y K) (exAE_A n) * (exAE_d K / Real.cosh h ^ 2) ^ n := by
  have hx := exAP_sech_sq_mem h
  have h1 := exAB_factor_bounds (exAG_nu K) (exAG_nu_support K) _ hx.1.le hx.2 n hn
  rw [exAP_factor_eq K hK h n hn]
  exact ⟨h1.1, h1.2.2, by linarith [h1.2.2]⟩

/-- **Absolute convergence of the logarithmic sum of the product, tex 720 and 3976.** For
`K ≥ 0` and every real `h`: `Σ_{n ≥ 1} |log(1 - A_n(y) (d sech² h)^n)| < ∞`. -/
theorem exAP_summable_abs_log (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    Summable fun n : ℕ ↦ |Real.log
      (1 - aeval (exAE_y K) (exAE_A (n + 1)) * (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))| := by
  have hx := exAP_sech_sq_mem h
  have h1 := ((exAB_summable_abs_log (exAG_nu K) (exAG_nu_support K) _ hx.1.le hx.2).2
    (exAP_summable_moment_div K hK)).1
  refine h1.congr fun n ↦ ?_
  rw [exAP_factor_eq K hK h (n + 1) (by omega)]

/-- The logarithm of the truncated product is the sum of the logarithms of its factors:
`exAP_psiProduct R K h = 3K + log(2 cosh h) + Σ_{n=1}^{R} log(1 - A_n(y) (d sech² h)^n)`. -/
theorem exAP_psiProduct_eq (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (R : ℕ) :
    exAP_psiProduct R K h = 3 * K + Real.log (2 * Real.cosh h) + ∑ n ∈ Finset.range R,
      Real.log (1 - aeval (exAE_y K) (exAE_A (n + 1)) *
        (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)) := by
  have hc : 0 < Real.cosh h := Real.cosh_pos h
  have hpos : ∀ n ∈ Finset.range R, (1 - aeval (exAE_y K) (exAE_A (n + 1)) *
      (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)) ≠ 0 := fun n _ ↦
    (exAP_factor_bounds K hK h (n + 1) (by omega)).2.2.ne'
  have hprod : ∏ n ∈ Finset.range R, (1 - aeval (exAE_y K) (exAE_A (n + 1)) *
      (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)) ≠ 0 := Finset.prod_ne_zero_iff.2 hpos
  rw [exAP_psiProduct, Real.log_mul (by positivity) hprod, Real.log_prod hpos,
    mul_right_comm, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- **(field:tail) for the series, tex 721-725.** For `R ≥ 1`, `K ≥ 0` and every real `h`, the
pressure `ψ_{3,R}` obtained by keeping the first `R` terms of (field:global-series) satisfies
`0 ≤ ψ_{3,R}(K, h) - ψ₃(K, h) ≤ √(π/R)`. -/
theorem exAP_series_tail (R : ℕ) (hR : 1 ≤ R) (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    0 ≤ exAP_psiSeries R K h - pressure (fun _ ↦ K) h ∧
      exAP_psiSeries R K h - pressure (fun _ ↦ K) h ≤ Real.sqrt (Real.pi / R) := by
  have hx := exAP_sech_sq_mem h
  have h1 := exAB_log_series_remainder (exAG_nu K) (exAG_nu_support K) (exAP_htail K hK) _
    hx.1.le hx.2 R hR
  have e : exAP_psiSeries R K h - pressure (fun _ ↦ K) h =
      1 / 2 * (-∫ t, Real.log (1 - t * (1 / Real.cosh h ^ 2)) ∂(exAG_nu K) -
        ∑ n ∈ Finset.range R,
          exAB_moment (exAG_nu K) (n + 1) * (1 / Real.cosh h ^ 2) ^ (n + 1) / (n + 1)) := by
    rw [exAP_psiSeries, exAP_pressure_eq K hK h, mul_sub, Finset.mul_sum]
    simp only [← exAP_series_term K hK h]
    ring
  rw [e]
  exact h1

/-- **(field:tail) for the product, tex 721-725.** For `R ≥ 1`, `K ≥ 0` and every real `h`,
the pressure `ψ_{3,R}` obtained by keeping the first `R` factors of (field:global-product)
satisfies `0 ≤ ψ_{3,R}(K, h) - ψ₃(K, h) ≤ √(π/R)`. -/
theorem exAP_product_tail (R : ℕ) (hR : 1 ≤ R) (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    0 ≤ exAP_psiProduct R K h - pressure (fun _ ↦ K) h ∧
      exAP_psiProduct R K h - pressure (fun _ ↦ K) h ≤ Real.sqrt (Real.pi / R) := by
  have hx := exAP_sech_sq_mem h
  have h1 := exAB_product_tail (exAG_nu K) (exAG_nu_support K) (exAP_htail K hK) _
    hx.1.le hx.2 R hR
  have e : exAP_psiProduct R K h - pressure (fun _ ↦ K) h =
      ∑ n ∈ Finset.range R, Real.log (1 - exAB_c (exAB_b (exAG_nu K)) (n + 1) *
        (1 / Real.cosh h ^ 2) ^ (n + 1)) -
        1 / 2 * ∫ t, Real.log (1 - t * (1 / Real.cosh h ^ 2)) ∂(exAG_nu K) := by
    rw [exAP_psiProduct_eq K hK h R, exAP_pressure_eq K hK h, exAP_sum_log_eq K hK h R]
    ring
  rw [e]
  exact h1

/-- **The omitted terms, tex 743.** For `R ≥ 1`, `K ≥ 0` and every real `h`, with
`x = sech² h`: the tail `Σ_{n > R} M_n(K) x^n/n` converges, the truncation error of
(field:global-series) is `½ Σ_{n > R} M_n(K) x^n/n`, and this is at most `√(π/R)`. -/
theorem exAP_omitted_terms (R : ℕ) (hR : 1 ≤ R) (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    Summable (fun n : ℕ ↦ exAE_M (n + R + 1) K * (1 / Real.cosh h ^ 2) ^ (n + R + 1) /
        ((n + R + 1 : ℕ) : ℝ)) ∧
      exAP_psiSeries R K h - pressure (fun _ ↦ K) h = 1 / 2 * ∑' n : ℕ,
        exAE_M (n + R + 1) K * (1 / Real.cosh h ^ 2) ^ (n + R + 1) / ((n + R + 1 : ℕ) : ℝ) ∧
      1 / 2 * ∑' n : ℕ, exAE_M (n + R + 1) K * (1 / Real.cosh h ^ 2) ^ (n + R + 1) /
        ((n + R + 1 : ℕ) : ℝ) ≤ Real.sqrt (Real.pi / R) := by
  have hx := exAP_sech_sq_mem h
  have h1 := exAB_moment_tail_le (exAG_nu K) (exAG_nu_support K) (exAP_htail K hK) R hR _
    hx.1.le hx.2
  simp only [exAG_moment_eq K hK] at h1
  refine ⟨h1.1, ?_, h1.2.2.1.trans h1.2.2.2⟩
  -- the remainder of a convergent series is the sum of its tail
  have h2 := (exAB_log_expansion_of_tail (exAG_nu K) (exAG_nu_support K)
    (exAP_htail K hK)).2 _ hx.1.le hx.2
  have h3 := h2.2
  simp only [exAG_moment_eq K hK] at h3
  have h4 := (hasSum_nat_add_iff' R).2 h3
  have e5 : (fun n : ℕ ↦ exAE_M (n + R + 1) K * (1 / Real.cosh h ^ 2) ^ (n + R + 1) /
      ((n + R + 1 : ℕ) : ℝ)) = fun n : ℕ ↦ exAE_M (n + R + 1) K *
        (1 / Real.cosh h ^ 2) ^ (n + R + 1) / ((n + R : ℕ) + 1 : ℝ) := by
    funext n
    push_cast
    ring_nf
  rw [e5, h4.tsum_eq, exAP_psiSeries, exAP_pressure_eq K hK h, mul_sub, Finset.mul_sum]
  simp only [exAP_series_term K hK h, exAG_moment_eq K hK]
  ring

/-! ### The positivity argument of the appendix for `ν_K` -/

/-- **The scaled product coefficients, tex 3973-3977 (inventory entry J112, instance).** For
`K ≥ 0`, with `c_n = d^n A_n(y)` and `b_n = M_n(K)/2`:

* `0 ≤ c_n ≤ b_n/n = M_n/(2n) ≤ 1/(2n)` for `n ≥ 1`;
* all factors are at least `1/2` on `0 ≤ x ≤ 1`: `1/2 ≤ 1 - c_n x^n`;
* `|log(1 - c_n x^n)| ≤ 2 c_n`, `Σ c_n < ∞`, `Σ_n |log(1 - c_n x^n)| ≤ 2 Σ_n c_n`;
* the negative logarithms sum to the moment series:
  `Σ_n -log(1 - c_n x^n) = ½ Σ_N M_N x^N/N` on `0 ≤ x ≤ 1`;
* omitting the factors with `n > R` changes the logarithm by at most the moment tail
  `½ Σ_{N > R} M_N x^N/N`. -/
theorem exAP_product_instance (K : ℝ) (hK : 0 ≤ K) :
    (∀ n : ℕ, 1 ≤ n → 0 ≤ exAE_d K ^ n * aeval (exAE_y K) (exAE_A n) ∧
      exAE_d K ^ n * aeval (exAE_y K) (exAE_A n) ≤ exAE_M n K / (2 * n) ∧
      exAE_M n K / (2 * n) ≤ 1 / (2 * n)) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ n : ℕ, 1 ≤ n →
      1 / 2 ≤ 1 - exAE_d K ^ n * aeval (exAE_y K) (exAE_A n) * x ^ n ∧
      |Real.log (1 - exAE_d K ^ n * aeval (exAE_y K) (exAE_A n) * x ^ n)| ≤
        2 * (exAE_d K ^ n * aeval (exAE_y K) (exAE_A n))) ∧
    (Summable fun n : ℕ ↦ exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_A (n + 1))) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (Summable fun n : ℕ ↦ |Real.log
        (1 - exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_A (n + 1)) * x ^ (n + 1))|) ∧
      ∑' n : ℕ, |Real.log
        (1 - exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_A (n + 1)) * x ^ (n + 1))| ≤
        2 * ∑' n : ℕ, exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_A (n + 1))) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (Summable fun N : ℕ ↦ exAE_M (N + 1) K * x ^ (N + 1) / (N + 1)) ∧
      HasSum (fun n : ℕ ↦ -Real.log
          (1 - exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_A (n + 1)) * x ^ (n + 1)))
        (1 / 2 * ∑' N : ℕ, exAE_M (N + 1) K * x ^ (N + 1) / (N + 1))) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ R : ℕ,
      0 ≤ ∑ n ∈ Finset.range R, Real.log
          (1 - exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_A (n + 1)) * x ^ (n + 1)) +
        1 / 2 * ∑' N : ℕ, exAE_M (N + 1) K * x ^ (N + 1) / (N + 1) ∧
      ∑ n ∈ Finset.range R, Real.log
          (1 - exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_A (n + 1)) * x ^ (n + 1)) +
        1 / 2 * ∑' N : ℕ, exAE_M (N + 1) K * x ^ (N + 1) / (N + 1) ≤
        1 / 2 * ∑' N : ℕ, exAE_M (N + R + 1) K * x ^ (N + R + 1) / ((N + R + 1 : ℕ) : ℝ)) := by
  have hν := exAG_nu_support K
  have hsum := exAP_summable_moment_div K hK
  have hc : ∀ n : ℕ, exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_A (n + 1)) =
      exAB_c (exAB_b (exAG_nu K)) (n + 1) := fun n ↦ exAP_c_eq K hK (n + 1) (by omega)
  refine ⟨fun n hn ↦ ?_, fun x hx0 hx1 n hn ↦ ?_, ?_, fun x hx0 hx1 ↦ ?_,
    fun x hx0 hx1 ↦ ?_, fun x hx0 hx1 R ↦ ?_⟩
  · have h := exAB_c_bounds (exAG_nu K) hν n hn
    rw [exAG_moment_eq K hK] at h
    rw [exAP_c_eq K hK n hn]
    exact h
  · rw [exAP_c_eq K hK n hn]
    exact ⟨(exAB_factor_bounds (exAG_nu K) hν x hx0 hx1 n hn).2.2,
      (exAB_summable_abs_log (exAG_nu K) hν x hx0 hx1).1 n hn⟩
  · simp only [hc]
    exact exAB_summable_c (exAG_nu K) hν hsum
  · simp only [hc]
    exact (exAB_summable_abs_log (exAG_nu K) hν x hx0 hx1).2 hsum
  · have hS := exAB_summable_moment_pow_div_of_le (exAG_nu K) hν x hx0 hx1 hsum
    have h := exAB_product_hasSum (exAG_nu K) hν x hx0 hx1 hS
    simp only [exAG_moment_eq K hK] at hS h
    simp only [hc]
    exact ⟨hS, h⟩
  · have hS := exAB_summable_moment_pow_div_of_le (exAG_nu K) hν x hx0 hx1 hsum
    have h := exAB_product_truncation (exAG_nu K) hν x hx0 hx1 hS R
    simp only [exAG_moment_eq K hK] at h
    simp only [hc]
    exact h

/-- **At `K = 0` all the scaled product coefficients vanish, tex 3977.** `c_n = d^n A_n(y) = 0`
at `K = 0` for every `n ≥ 1` (indeed `d(0) = 0`). -/
theorem exAP_c_zero (n : ℕ) (hn : 1 ≤ n) :
    exAE_d 0 ^ n * aeval (exAE_y 0) (exAE_A n) = 0 := by
  have hd : exAE_d 0 = 0 := by simp [exAE_d, exAE_y]
  rw [hd, zero_pow (by omega), zero_mul]

/-! ### Theorem field:global -/

/-- **Theorem field:global (global pressure in a magnetic field), tex 704-732 (inventory entry
J53).** With `ψ₃(K, h) = pressure (fun _ ↦ K) h`, `y = e^{-4K} = exAE_y K`,
`d = (1 - y)/4 = exAE_d K`, `x = sech² h = 1/cosh² h`, the regularized kernel
`𝒦(K, u) = exAG_kernel K u` of (ons:regularized-kernel), the moment polynomials
`B_n = exAE_B n` and the product polynomials `A_n` of (field:product-recursion):

* **(a)** (field:global-integral): for `K ≥ 0` and every real `h`, the kernel is integrable on
  `(|tanh h|, 1)` and `ψ₃(K, h) = 3K + log(2 cosh h) - ∫_{|tanh h|}^1 𝒦(K, u) du`;
* **(b)** (field:global-series):
  `ψ₃(K, h) = 3K + log(2 cosh h) - Σ_{n ≥ 1} (B_n(y)/n) (d sech² h)^n` (convergent series);
* **(c)** the polynomials `A_n` of (field:product-recursion) (over `ℚ`: `exAE_AQ n`, with
  `n A_n = B_n - Σ_{m ∣ n, m < n} m A_m^{n/m}`) belong to `ℤ[y]` (`exAE_A n` has image
  `exAE_AQ n`) and have degree at most `2n`;
* **(d)** (field:global-product):
  `exp ψ₃(K, h) = 2 e^{3K} cosh h ∏_{n ≥ 1} [1 - A_n(y) (d x)^n]` (limit of partial products);
* **(e)** (field:moments): `M_n(K) = 2 d^n B_n(y)` are the moments `∫ λ^n dν_K` of the
  thermodynamic measure, and `B_n = Σ_{m ∣ n} m A_m^{n/m}`;
* **(f)** the factors of the product are positive (in fact `≥ 1/2`) and the logarithmic sums
  converge absolutely (the sum of the logarithms of the factors, and the series (b));
* **(g)** (field:tail): for `R ≥ 1`, `0 ≤ ψ_{3,R}(K, h) - ψ₃(K, h) ≤ √(π/R)` uniformly in
  `K ≥ 0` and `h`, both for `ψ_{3,R} = exAP_psiSeries R K h` (the first `R` terms of the series)
  and for `ψ_{3,R} = exAP_psiProduct R K h` (the first `R` factors of the product);
* **(h)** (field:height): `|[y^k] B_n| < 2^{8n-1}` and `|[y^k] A_n| < 2^{8n-1}` for `n ≥ 1` and
  every `k`.

The index `n ≥ 1` of series and products is written `n + 1`. -/
theorem exAP_field_global :
    (∀ K : ℝ, 0 ≤ K → ∀ h : ℝ,
      IntegrableOn (exAG_kernel K) (Set.Ioo |Real.tanh h| 1) ∧
      pressure (fun _ ↦ K) h = 3 * K + Real.log (2 * Real.cosh h) -
        ∫ u in Set.Ioo |Real.tanh h| 1, exAG_kernel K u) ∧
    (∀ K : ℝ, 0 ≤ K → ∀ h : ℝ, HasSum (fun n : ℕ ↦
        aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
          (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))
        (3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h)) ∧
    ((∀ n : ℕ, 1 ≤ n → (n : ℚ[X]) * exAE_AQ n = (exAE_B n).map (Int.castRingHom ℚ) -
        ∑ m ∈ n.properDivisors, (m : ℚ[X]) * exAE_AQ m ^ (n / m)) ∧
      ∀ n : ℕ, (exAE_A n).map (Int.castRingHom ℚ) = exAE_AQ n ∧
        (exAE_A n).natDegree ≤ 2 * n) ∧
    (∀ K : ℝ, 0 ≤ K → ∀ h : ℝ, Tendsto (fun R : ℕ ↦ 2 * Real.exp (3 * K) * Real.cosh h *
        ∏ n ∈ Finset.range R,
          (1 - aeval (exAE_y K) (exAE_A (n + 1)) * (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)))
        atTop (𝓝 (Real.exp (pressure (fun _ ↦ K) h)))) ∧
    ((∀ K : ℝ, 0 ≤ K → ∀ n : ℕ, 1 ≤ n →
        ∫ t, t ^ n ∂(exAG_nu K) = exAE_M n K ∧
        exAE_M n K = 2 * exAE_d K ^ n * aeval (exAE_y K) (exAE_B n)) ∧
      ∀ n : ℕ, 1 ≤ n → exAE_B n = ∑ m ∈ n.divisors, (m : ℤ[X]) * exAE_A m ^ (n / m)) ∧
    ((∀ K : ℝ, 0 ≤ K → ∀ h : ℝ, ∀ n : ℕ, 1 ≤ n →
        1 / 2 ≤ 1 - aeval (exAE_y K) (exAE_A n) * (exAE_d K / Real.cosh h ^ 2) ^ n ∧
        0 < 1 - aeval (exAE_y K) (exAE_A n) * (exAE_d K / Real.cosh h ^ 2) ^ n) ∧
      (∀ K : ℝ, 0 ≤ K → ∀ h : ℝ, Summable fun n : ℕ ↦ |Real.log
        (1 - aeval (exAE_y K) (exAE_A (n + 1)) * (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))|) ∧
      ∀ K : ℝ, 0 ≤ K → ∀ h : ℝ, Summable fun n : ℕ ↦
        |aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
          (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)|) ∧
    (∀ R : ℕ, 1 ≤ R → ∀ K : ℝ, 0 ≤ K → ∀ h : ℝ,
      (0 ≤ exAP_psiSeries R K h - pressure (fun _ ↦ K) h ∧
        exAP_psiSeries R K h - pressure (fun _ ↦ K) h ≤ Real.sqrt (Real.pi / R)) ∧
      (0 ≤ exAP_psiProduct R K h - pressure (fun _ ↦ K) h ∧
        exAP_psiProduct R K h - pressure (fun _ ↦ K) h ≤ Real.sqrt (Real.pi / R))) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
      |(exAE_B n).coeff k| < 2 ^ (8 * n - 1) ∧ |(exAE_A n).coeff k| < 2 ^ (8 * n - 1)) :=
  ⟨fun K hK h ↦ exAP_global_integral K hK h,
    fun K hK h ↦ exAP_global_series K hK h,
    ⟨fun n hn ↦ exAE_AQ_recursion n hn, fun n ↦ ⟨exAE_A_map n, exAE_A_natDegree_le n⟩⟩,
    fun K hK h ↦ exAP_global_product K hK h,
    ⟨fun K hK n hn ↦ ⟨exAG_nu_moment K hK n, exAG_M_eq K n hn⟩, fun n hn ↦ exAE_divisor n hn⟩,
    ⟨fun K hK h n hn ↦ (exAP_factor_bounds K hK h n hn).2,
      fun K hK h ↦ exAP_summable_abs_log K hK h,
      fun K hK h ↦ exAP_summable_abs_series K hK h⟩,
    fun R hR K hK h ↦ ⟨exAP_series_tail R hR K hK h, exAP_product_tail R hR K hK h⟩,
    fun n hn k ↦ exAF_field_height n hn k⟩

end Ising3D
