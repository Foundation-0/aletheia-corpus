import Ising.PaperII.Moments.Thermodynamics.Measure
import Ising.PaperII.Moments.Thermodynamics.Magnetization
import Ising.PaperII.Moments.Measures.Log
import Ising.Shared.Pressure.LeeYang.LogPotential
import Ising.Shared.HighField.LatticeGas.MayerLimit

/-!
# Stage ExAG: the pressure in a field and the magnetization as integrals against `ν_K`

Tex 646-655 of `cubic_ising_onsager.tex` (inventory entries J44 and J46, the formulas): for
`K ≥ 0` and `h > 0`,

* (ons:field-pressure) `ψ₃(K, h) = 3K + log(2 cosh h) + ½ ∫ log(1 - λ sech² h) dν_K(λ)`
  (`exAG_field_pressure_x`, `exAG_field_pressure`);
* (ons:field-mag) `m(K, h) = ∂_h ψ₃(K, h) = u ∫ dν_K(λ)/(1 - λ(1 - u²))`, `u = tanh h`
  (`exAG_mag_formula`).

The paper obtains (ons:field-pressure) as the limit of the finite-volume pressures on tori
through the fold product. Here it is derived from the library's field series
`ψ₃(K, h) = 3K + h + Σ_n b_n(K) e^{-2hn}` (`mayerCoeff_spec`), the logarithmic potential of the
Lee–Yang measure (`hasSum_integral_log_norm_one_sub_mul`) and the fold identity
`log|1 - x z| = log(1 + x) + ½ log(1 - λ · 4x/(1 + x)²)`, `λ = (1 + Re z)/2`, with
`4x/(1 + x)² = sech² h` at `x = e^{-2h}` (`exAG_fold_log`, `exAG_sech_sq_exp`). The magnetization
formula follows by differentiation under the integral sign (`exAG_log_integral_hasDerivAt`).
-/

open Filter Topology MeasureTheory

set_option autoImplicit false

namespace Ising3D

/-- `sech² h = 1 - tanh² h`. -/
theorem exAG_one_div_cosh_sq (h : ℝ) : 1 / Real.cosh h ^ 2 = 1 - Real.tanh h ^ 2 := by
  have hc : Real.cosh h ≠ 0 := (Real.cosh_pos h).ne'
  have h2 := Real.cosh_sq h
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith

/-- For `h ≠ 0`, `0 < sech² h < 1`. -/
theorem exAG_one_div_cosh_sq_mem (h : ℝ) (hh : h ≠ 0) :
    0 < 1 / Real.cosh h ^ 2 ∧ 1 / Real.cosh h ^ 2 < 1 := by
  have hc : 1 < Real.cosh h := Real.one_lt_cosh.2 hh
  have h2 : 1 < Real.cosh h ^ 2 := by nlinarith
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  exact h2

/-- With `x = e^{-2h}`: `4x/(1 + x)² = sech² h`. -/
theorem exAG_sech_sq_exp (h : ℝ) :
    4 * Real.exp (-2 * h) / (1 + Real.exp (-2 * h)) ^ 2 = 1 / Real.cosh h ^ 2 := by
  have hE : 0 < Real.exp h := Real.exp_pos h
  have h1 : Real.exp (-2 * h) = (Real.exp h)⁻¹ * (Real.exp h)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  rw [Real.cosh_eq, Real.exp_neg, h1]
  field_simp
  ring

/-- `h + log(1 + e^{-2h}) = log(2 cosh h)`. -/
theorem exAG_log_two_cosh (h : ℝ) :
    h + Real.log (1 + Real.exp (-2 * h)) = Real.log (2 * Real.cosh h) := by
  have h1 : 2 * Real.cosh h = Real.exp h * (1 + Real.exp (-2 * h)) := by
    rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add, show h + -2 * h = -h by ring]
    ring
  rw [h1, Real.log_mul (Real.exp_pos h).ne' (by positivity), Real.log_exp]

/-- **The fold identity.** For `0 < x < 1` and `z` on the unit circle, with
`λ = (1 + Re z)/2 = cos²(θ/2)`:
`log|1 - x z| = log(1 + x) + ½ log(1 - λ · 4x/(1 + x)²)`. -/
theorem exAG_fold_log (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (z : Circle) :
    Real.log ‖1 - (x : ℂ) * (z : ℂ)‖ = Real.log (1 + x) +
      1 / 2 * Real.log (1 - (1 + (z : ℂ).re) / 2 * (4 * x / (1 + x) ^ 2)) := by
  have hz : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, Circle.norm_coe, one_pow]
  have ha := abs_le.1 (Complex.abs_re_le_norm (z : ℂ))
  rw [Circle.norm_coe] at ha
  have hsq : ‖1 - (x : ℂ) * (z : ℂ)‖ ^ 2 = 1 - 2 * x * (z : ℂ).re + x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linear_combination x ^ 2 * hz
  have h1x : 0 < 1 + x := by linarith
  have hnum : 0 < 1 - 2 * x * (z : ℂ).re + x ^ 2 := by
    have h1 := mul_pos (sub_pos.2 hx1) (sub_pos.2 hx1)
    have h2 := mul_nonneg hx0.le (sub_nonneg.2 ha.2)
    nlinarith
  have hB : 1 - (1 + (z : ℂ).re) / 2 * (4 * x / (1 + x) ^ 2) =
      (1 - 2 * x * (z : ℂ).re + x ^ 2) / (1 + x) ^ 2 := by
    field_simp
    ring
  have hBpos : 0 < 1 - (1 + (z : ℂ).re) / 2 * (4 * x / (1 + x) ^ 2) := by
    rw [hB]
    exact div_pos hnum (by positivity)
  have hprod : ‖1 - (x : ℂ) * (z : ℂ)‖ ^ 2 =
      (1 + x) ^ 2 * (1 - (1 + (z : ℂ).re) / 2 * (4 * x / (1 + x) ^ 2)) := by
    rw [hsq, hB]
    field_simp
  have hlog := congrArg Real.log hprod
  rw [Real.log_pow, Real.log_mul (by positivity) hBpos.ne', Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- The pressure in a field as a logarithmic potential of the Lee–Yang measure: for `K ≥ 0` and
`h > 0`, `ψ₃(K, h) = 3K + h + ∫ log|1 - e^{-2h} z| dμ_K(z)`. -/
theorem exAG_pressure_mu (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    pressure (fun _ ↦ K) h = 3 * K + h +
      ∫ z : Circle, Real.log ‖1 - ((Real.exp (-2 * h) : ℝ) : ℂ) * (z : ℂ)‖ ∂(exAG_mu K) := by
  obtain ⟨-, -, hmom⟩ := exAG_mu_spec K hK
  obtain ⟨-, h0, -, hsum⟩ := mayerCoeff_spec K hK
  have heq : ∀ x : ℝ, 0 < x → x < 1 →
      ∫ z : Circle, Real.log ‖1 - (x : ℂ) * (z : ℂ)‖ ∂(exAG_mu K) =
        pressure (fun _ ↦ K) (-(Real.log x) / 2) - 3 * K + Real.log x / 2 := by
    intro x hx0 hx1
    have h1 := hasSum_integral_log_norm_one_sub_mul (exAG_mu K) x hx0.le hx1
    have h2 := (hasSum_nat_add_iff' 1).2 (hsum x hx0 hx1)
    simp only [Finset.range_one, Finset.sum_singleton, h0, zero_mul, sub_zero] at h2
    have h1' : HasSum (fun n : ℕ ↦ mayerCoeff (n + 1) K * x ^ (n + 1))
        (∫ z : Circle, Real.log ‖1 - (x : ℂ) * (z : ℂ)‖ ∂(exAG_mu K)) := by
      convert h1 using 1
      funext n
      rw [hmom (n + 1) (by omega)]
      push_cast
      field_simp
    exact h1'.unique h2
  have h3 := heq (Real.exp (-2 * h)) (Real.exp_pos _) (Real.exp_lt_one_iff.2 (by linarith))
  rw [Real.log_exp, show -(-2 * h) / 2 = h by ring] at h3
  rw [h3]
  ring

/-- **(ons:field-pressure), tex 646-650, in the variable `x = sech² h`.** For `K ≥ 0` and
`h > 0` the function `λ ↦ log(1 - λ sech² h)` is `ν_K`-integrable and
`ψ₃(K, h) = 3K + log(2 cosh h) + ½ ∫ log(1 - λ sech² h) dν_K(λ)`. -/
theorem exAG_field_pressure_x (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    Integrable (fun t : ℝ ↦ Real.log (1 - t * (1 / Real.cosh h ^ 2))) (exAG_nu K) ∧
    pressure (fun _ ↦ K) h = 3 * K + Real.log (2 * Real.cosh h) +
      1 / 2 * ∫ t, Real.log (1 - t * (1 / Real.cosh h ^ 2)) ∂(exAG_nu K) := by
  have hs := exAG_one_div_cosh_sq_mem h hh.ne'
  have hint := (exAB_log_expansion (exAG_nu K) (exAG_nu_support K) _ hs.1.le hs.2).1
  refine ⟨hint, ?_⟩
  have hx0 : 0 < Real.exp (-2 * h) := Real.exp_pos _
  have hx1 : Real.exp (-2 * h) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hmeas : Measurable (fun t : ℝ ↦ Real.log (1 + Real.exp (-2 * h)) +
      1 / 2 * Real.log (1 - t * (1 / Real.cosh h ^ 2))) := by
    fun_prop
  have hcongr : ∫ z : Circle, Real.log ‖1 - ((Real.exp (-2 * h) : ℝ) : ℂ) * (z : ℂ)‖
      ∂(exAG_mu K) = ∫ t, (Real.log (1 + Real.exp (-2 * h)) +
        1 / 2 * Real.log (1 - t * (1 / Real.cosh h ^ 2))) ∂(exAG_nu K) := by
    rw [exAG_integral_nu K _ hmeas.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only
    rw [exAG_fold_log _ hx0 hx1 z, exAG_sech_sq_exp]
  rw [exAG_pressure_mu K hK h hh, hcongr, integral_add (integrable_const _) (hint.const_mul _),
    integral_const, integral_const_mul, probReal_univ, one_smul]
  linarith [exAG_log_two_cosh h]

/-- Differentiation under the integral sign: for a probability measure `ν` carried by `[0,1]`
and `0 ≤ x < 1`, the function `t ↦ t/(1 - t x)` is integrable and
`d/dx ∫ log(1 - t x) dν(t) = -∫ t/(1 - t x) dν(t)`. -/
theorem exAG_log_integral_hasDerivAt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Integrable (fun t : ℝ ↦ t / (1 - t * x)) ν ∧
    HasDerivAt (fun x : ℝ ↦ ∫ t, Real.log (1 - t * x) ∂ν) (-∫ t, t / (1 - t * x) ∂ν) x := by
  have hae := exAB_ae_mem ν hν
  have hx2 : 0 < 1 - (1 + x) / 2 := by linarith
  have hxx : x < (1 + x) / 2 := by linarith
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Iio ((1 + x) / 2),
      1 - (1 + x) / 2 ≤ 1 - t * y := by
    intro t ht y hy
    rw [Set.mem_Iio] at hy
    rcases le_or_gt 0 y with h0 | h0
    · nlinarith [mul_le_mul_of_nonneg_right ht.2 h0]
    · nlinarith [mul_nonneg ht.1 (neg_nonneg.2 h0.le)]
  have hbound : ∀ᵐ t ∂ν, ∀ y ∈ Set.Iio ((1 + x) / 2),
      ‖-(t / (1 - t * y))‖ ≤ 1 / (1 - (1 + x) / 2) := by
    filter_upwards [hae] with t ht y hy
    have h1 := hpos t ht y hy
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht.1 (by linarith))]
    exact div_le_div₀ zero_le_one ht.2 hx2 h1
  have hdiff : ∀ᵐ t ∂ν, ∀ y ∈ Set.Iio ((1 + x) / 2),
      HasDerivAt (fun y : ℝ ↦ Real.log (1 - t * y)) (-(t / (1 - t * y))) y := by
    filter_upwards [hae] with t ht y hy
    have h1 := hpos t ht y hy
    have hd : HasDerivAt (fun y : ℝ ↦ 1 - t * y) (-t) y := by
      simpa using ((hasDerivAt_id y).const_mul t).const_sub 1
    rw [← neg_div]
    exact hd.log (by linarith)
  obtain ⟨hI, hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun y t ↦ Real.log (1 - t * y)) (F' := fun y t ↦ -(t / (1 - t * y)))
    (x₀ := x) (s := Set.Iio ((1 + x) / 2)) (bound := fun _ ↦ 1 / (1 - (1 + x) / 2))
    (Iio_mem_nhds hxx)
    (Eventually.of_forall fun y ↦
      (by fun_prop : Measurable fun t : ℝ ↦ Real.log (1 - t * y)).aestronglyMeasurable)
    (exAB_log_expansion ν hν x hx0 hx1).1
    (by fun_prop : Measurable fun t : ℝ ↦ -(t / (1 - t * x))).aestronglyMeasurable
    hbound (integrable_const _) hdiff
  refine ⟨integrable_fun_neg_iff.1 hI, ?_⟩
  rw [← integral_neg]
  exact hD

/-- For a probability measure `ν` carried by `[0,1]` and `0 ≤ x < 1`, the function
`t ↦ 1/(1 - t x)` is integrable and `∫ dν(t)/(1 - t x) = 1 + x ∫ t/(1 - t x) dν(t)`. -/
theorem exAG_fl_resolvent_integral (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Integrable (fun t : ℝ ↦ 1 / (1 - t * x)) ν ∧
    ∫ t, 1 / (1 - t * x) ∂ν = 1 + x * ∫ t, t / (1 - t * x) ∂ν := by
  have hJ := (exAG_log_integral_hasDerivAt ν hν x hx0 hx1).1
  have hpt : ∀ᵐ t ∂ν, 1 + x * (t / (1 - t * x)) = 1 / (1 - t * x) := by
    filter_upwards [exAB_ae_mem ν hν] with t ht
    have h1 : 1 - t * x ≠ 0 := by nlinarith [mul_le_mul_of_nonneg_right ht.2 hx0]
    rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  have hint : Integrable (fun t : ℝ ↦ 1 + x * (t / (1 - t * x))) ν :=
    (integrable_const _).add (hJ.const_mul _)
  refine ⟨hint.congr hpt, ?_⟩
  rw [← integral_congr_ae hpt, integral_add (integrable_const _) (hJ.const_mul _),
    integral_const, integral_const_mul, probReal_univ, one_smul]

/-- The derivative in `h` of `3K + log(2 cosh h) + ½ ∫ log(1 - t sech² h) dν(t)` for a
probability measure `ν` carried by `[0,1]` and `h ≠ 0`: it is
`tanh h ∫ dν(t)/(1 - t (1 - tanh² h))`. -/
theorem exAG_fl_hasDerivAt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (K h : ℝ) (hh : h ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ 3 * K + Real.log (2 * Real.cosh y) +
        1 / 2 * ∫ t, Real.log (1 - t * (1 / Real.cosh y ^ 2)) ∂ν)
      (Real.tanh h * ∫ t, 1 / (1 - t * (1 - Real.tanh h ^ 2)) ∂ν) h := by
  have hs := exAG_one_div_cosh_sq_mem h hh
  rw [← exAG_one_div_cosh_sq h]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / Real.cosh h ^ 2 := ⟨_, rfl⟩
  rw [← hx] at hs ⊢
  have hJ := (exAG_log_integral_hasDerivAt ν hν x hs.1.le hs.2).2
  have hc : Real.cosh h ≠ 0 := (Real.cosh_pos h).ne'
  have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (2 * Real.cosh y)) (Real.tanh h) h := by
    have h1 := ((Real.hasDerivAt_cosh h).const_mul 2).log (by positivity)
    convert h1 using 1
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hd2 : HasDerivAt (fun y : ℝ ↦ 1 / Real.cosh y ^ 2) (-(2 * Real.tanh h * x)) h := by
    have h1 := ((Real.hasDerivAt_cosh h).fun_pow 2).fun_inv (pow_ne_zero 2 hc)
    simp only [← one_div] at h1
    refine h1.congr_deriv ?_
    rw [hx, Real.tanh_eq_sinh_div_cosh]
    push_cast
    field_simp
  have hd3 : HasDerivAt (fun y : ℝ ↦ ∫ t, Real.log (1 - t * (1 / Real.cosh y ^ 2)) ∂ν)
      ((-∫ t, t / (1 - t * x) ∂ν) * -(2 * Real.tanh h * x)) h := hJ.comp_of_eq h hd2 hx
  refine ((hd1.const_add (3 * K)).fun_add (hd3.const_mul (1 / 2))).congr_deriv ?_
  rw [(exAG_fl_resolvent_integral ν hν x hs.1.le hs.2).2]
  ring

/-- **(ons:field-mag), tex 652-653.** For `K ≥ 0` and `h > 0`, with `u = tanh h`: the function
`λ ↦ 1/(1 - λ(1 - u²))` is `ν_K`-integrable and
`m(K, h) = ∂_h ψ₃(K, h) = u ∫ dν_K(λ)/(1 - λ(1 - u²))`. -/
theorem exAG_mag_formula (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    Integrable (fun t : ℝ ↦ 1 / (1 - t * (1 - Real.tanh h ^ 2))) (exAG_nu K) ∧
    exAG_mag K h =
      Real.tanh h * ∫ t, 1 / (1 - t * (1 - Real.tanh h ^ 2)) ∂(exAG_nu K) := by
  have hs := exAG_one_div_cosh_sq_mem h hh.ne'
  refine ⟨?_, ?_⟩
  · rw [← exAG_one_div_cosh_sq h]
    exact (exAG_fl_resolvent_integral (exAG_nu K) (exAG_nu_support K) _ hs.1.le hs.2).1
  · have hG := exAG_fl_hasDerivAt (exAG_nu K) (exAG_nu_support K) K h hh.ne'
    have hev : (fun y : ℝ ↦ pressure (fun _ ↦ K) y) =ᶠ[𝓝 h] fun y : ℝ ↦
        3 * K + Real.log (2 * Real.cosh y) +
          1 / 2 * ∫ t, Real.log (1 - t * (1 / Real.cosh y ^ 2)) ∂(exAG_nu K) := by
      filter_upwards [Ioi_mem_nhds hh] with y hy
      exact (exAG_field_pressure_x K hK y hy).2
    exact (hG.congr_of_eventuallyEq hev).deriv

/-- **Inventory entries J44 and J46 (formulas): (ons:field-pressure) and (ons:field-mag), tex
646-653.** For `K ≥ 0` and `h > 0`:
`ψ₃(K, h) = 3K + log(2 cosh h) + ½ ∫ log(1 - λ sech² h) dν_K(λ)` and
`m(K, h) = ∂_h ψ₃(K, h) = u ∫ dν_K(λ)/(1 - λ(1 - u²))` with `u = tanh h`; both integrands are
`ν_K`-integrable. -/
theorem exAG_field_pressure (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    Integrable (fun t : ℝ ↦ Real.log (1 - t / Real.cosh h ^ 2)) (exAG_nu K) ∧
    pressure (fun _ ↦ K) h = 3 * K + Real.log (2 * Real.cosh h) +
      (1 / 2) * ∫ t, Real.log (1 - t / Real.cosh h ^ 2) ∂(exAG_nu K) ∧
    Integrable (fun t : ℝ ↦ 1 / (1 - t * (1 - Real.tanh h ^ 2))) (exAG_nu K) ∧
    exAG_mag K h =
      Real.tanh h * ∫ t, 1 / (1 - t * (1 - Real.tanh h ^ 2)) ∂(exAG_nu K) := by
  obtain ⟨h1, h2⟩ := exAG_field_pressure_x K hK h hh
  obtain ⟨h3, h4⟩ := exAG_mag_formula K hK h hh
  simp only [mul_one_div] at h1 h2
  exact ⟨h1, h2, h3, h4⟩

end Ising3D
