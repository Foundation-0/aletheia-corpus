import ExactKreiss.Base
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fourier Recovery (9) and Angular Projection Identity

Proves:
- `integral_norm_eq_quarter_projection`:
  `∫_0^{2π} ‖g θ‖ dθ = (1 / 4) * ∫_0^{2π} (∫_0^{2π} |Re(e^{-i α} g θ)| dθ) dα`
- `fourier_deriv_bound`:
  `‖y ((A ^ n) x)‖ ≤ ((1 + s)^(n + 1) / (n + 1)) * (1 / (2 π)) * ∫_0^{2π} ‖scalarResDeriv A s x y θ‖ dθ`
- `norm_scalarResDeriv_hilbert_le`:
  on a Hilbert space, for `y_dual = toDual ℂ H y`,
  `‖scalarResDeriv A s x y_dual θ‖ ≤ (1 + s) * ‖resolvent A z x‖ * ‖resolvent (adjoint A) (conj z) y‖`.
-/

noncomputable section

namespace ExactKreiss

open Real MeasureTheory intervalIntegral
open scoped ENNReal NNReal InnerProductSpace

/-- Integral of `|cos θ|` over `[0, 2π]` equals `4`. -/
theorem integral_abs_cos_two_pi : ∫ θ in (0 : ℝ)..2 * π, |Real.cos θ| = 4 := by
  have hc : Continuous (fun θ : ℝ => |Real.cos θ|) := Real.continuous_cos.abs
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun θ : ℝ => |Real.cos θ|) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have h1 : ∫ θ in (0 : ℝ)..2 * π, |Real.cos θ| =
      (∫ θ in (0 : ℝ)..π / 2, |Real.cos θ|) +
      (∫ θ in (π / 2 : ℝ)..π, |Real.cos θ|) +
      (∫ θ in (π : ℝ)..3 * π / 2, |Real.cos θ|) +
      (∫ θ in (3 * π / 2 : ℝ)..2 * π, |Real.cos θ|) := by
    rw [integral_add_adjacent_intervals (hint 0 (π / 2)) (hint (π / 2) π),
      integral_add_adjacent_intervals (hint 0 π) (hint π (3 * π / 2)),
      integral_add_adjacent_intervals (hint 0 (3 * π / 2)) (hint (3 * π / 2) (2 * π))]
  rw [h1]
  have q1 : ∫ θ in (0 : ℝ)..π / 2, |Real.cos θ| = 1 := by
    have hcongr : ∫ θ in (0 : ℝ)..π / 2, |Real.cos θ| = ∫ θ in (0 : ℝ)..π / 2, Real.cos θ :=
      intervalIntegral.integral_congr fun θ hθ => by
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at hθ
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩)
    rw [hcongr, integral_cos]
    simp
  have q2 : ∫ θ in (π / 2 : ℝ)..π, |Real.cos θ| = 1 := by
    have hcongr : ∫ θ in (π / 2 : ℝ)..π, |Real.cos θ| = ∫ θ in (π / 2 : ℝ)..π, -Real.cos θ :=
      intervalIntegral.integral_congr fun θ hθ => by
        rw [Set.uIcc_of_le (by linarith [pi_pos] : π / 2 ≤ π)] at hθ
        exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, pi_pos]))
    rw [hcongr, intervalIntegral.integral_neg, integral_cos]
    simp
  have q3 : ∫ θ in (π : ℝ)..3 * π / 2, |Real.cos θ| = 1 := by
    have hcongr : ∫ θ in (π : ℝ)..3 * π / 2, |Real.cos θ| = ∫ θ in (π : ℝ)..3 * π / 2, -Real.cos θ :=
      intervalIntegral.integral_congr fun θ hθ => by
        rw [Set.uIcc_of_le (by linarith [pi_pos] : π ≤ 3 * π / 2)] at hθ
        exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1, pi_pos]) (by linarith [hθ.2]))
    rw [hcongr, intervalIntegral.integral_neg, integral_cos]
    have hsin : Real.sin (3 * π / 2) = -1 := by
      rw [show (3 * π / 2 : ℝ) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hsin, Real.sin_pi]
    norm_num
  have q4 : ∫ θ in (3 * π / 2 : ℝ)..2 * π, |Real.cos θ| = 1 := by
    have hcongr : ∫ θ in (3 * π / 2 : ℝ)..2 * π, |Real.cos θ| = ∫ θ in (3 * π / 2 : ℝ)..2 * π, Real.cos θ :=
      intervalIntegral.integral_congr fun θ hθ => by
        rw [Set.uIcc_of_le (by linarith [pi_pos] : 3 * π / 2 ≤ 2 * π)] at hθ
        have hcos : Real.cos θ = Real.cos (θ - 2 * π) := (Real.cos_sub_two_pi θ).symm
        rw [hcos]
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2, pi_pos]⟩)
    rw [hcongr, integral_cos]
    have hsin : Real.sin (3 * π / 2) = -1 := by
      rw [show (3 * π / 2 : ℝ) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [Real.sin_two_pi, hsin]
    norm_num
  linarith

/-- Projection identity: `∫_0^{2π} |Re(e^{-i α} w)| dα = 4 ‖w‖` for every `w : ℂ`. -/
theorem integral_abs_re_exp_neg_mul (w : ℂ) :
    ∫ α in (0 : ℝ)..2 * π, |(Complex.exp (-(α : ℂ) * Complex.I) * w).re| = 4 * ‖w‖ := by
  by_cases hw : w = 0
  · simp [hw]
  · set β := w.arg
    have hw_polar : w = (‖w‖ : ℂ) * Complex.exp ((β : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I w).symm
    have hre : ∀ α : ℝ, |(Complex.exp (-(α : ℂ) * Complex.I) * w).re| =
        ‖w‖ * |Real.cos (α - β)| := by
      intro α
      conv_lhs => rw [hw_polar]
      rw [mul_left_comm, ← Complex.exp_add]
      have harg : -(α : ℂ) * Complex.I + (β : ℂ) * Complex.I = ((β - α : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, abs_mul, abs_of_nonneg (norm_nonneg w),
        show β - α = -(α - β) by ring, Real.cos_neg]
    simp_rw [hre]
    rw [intervalIntegral.integral_const_mul]
    have hper : Function.Periodic (fun α : ℝ => |Real.cos α|) (2 * π) := by
      intro α; simp [Real.cos_add_two_pi]
    have hshift : ∫ α in (0 : ℝ)..2 * π, |Real.cos (α - β)| =
        ∫ α in (0 : ℝ)..2 * π, |Real.cos α| := by
      rw [intervalIntegral.integral_comp_sub_right (fun x => |Real.cos x|) β]
      have := hper.intervalIntegral_add_eq (-β) 0
      simpa [sub_eq_add_neg, add_comm] using this
    rw [hshift, integral_abs_cos_two_pi]
    ring

/-- Angular projection identity:
`∫_0^{2π} ‖g θ‖ dθ = (1 / 4) ∫_0^{2π} (∫_0^{2π} |Re(e^{-i α} g θ)| dθ) dα`. -/
theorem integral_norm_eq_quarter_projection {g : ℝ → ℂ} (hg : Continuous g) :
    ∫ θ in (0 : ℝ)..2 * π, ‖g θ‖ =
      (1 / 4 : ℝ) * ∫ α in (0 : ℝ)..2 * π,
        ∫ θ in (0 : ℝ)..2 * π, |(Complex.exp (-(α : ℂ) * Complex.I) * g θ).re| := by
  let F : ℝ → ℝ → ℝ := fun θ α => |(Complex.exp (-(α : ℂ) * Complex.I) * g θ).re|
  have hF_cont : Continuous (Function.uncurry F) := by
    have h1 : Continuous (fun p : ℝ × ℝ => Complex.exp (-(p.2 : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp continuous_snd).neg).mul continuous_const)
    have h2 : Continuous (fun p : ℝ × ℝ => g p.1) := hg.comp continuous_fst
    exact Complex.continuous_re.comp (h1.mul h2) |>.abs
  have hswap : ∫ θ in (0 : ℝ)..2 * π, ∫ α in (0 : ℝ)..2 * π, F θ α =
      ∫ α in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..2 * π, F θ α := by
    have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
    simp_rw [intervalIntegral.integral_of_le h2pi]
    apply MeasureTheory.integral_integral_swap
    rw [Measure.prod_restrict]
    have hint : IntegrableOn (Function.uncurry F)
        (Set.Icc (0 : ℝ) (2 * π) ×ˢ Set.Icc (0 : ℝ) (2 * π)) (volume.prod volume) :=
      hF_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact hint.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hinner : ∫ θ in (0 : ℝ)..2 * π, ∫ α in (0 : ℝ)..2 * π, F θ α =
      4 * ∫ θ in (0 : ℝ)..2 * π, ‖g θ‖ := by
    simp_rw [F, integral_abs_re_exp_neg_mul]
    exact intervalIntegral.integral_const_mul 4 (fun θ => ‖g θ‖)
  linarith

section ResolventCurve

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Scalar resolvent function on the circle `|z| = 1 + s`: `f(θ) = y ((z - A)⁻¹ x)`. -/
def scalarRes (A : X →L[ℂ] X) (s : ℝ) (x : X) (y : StrongDual ℂ X) (θ : ℝ) : ℂ :=
  y (resolvent A (((1 + s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) x)

/-- Derivative of `scalarRes A s x y` with respect to `θ`. -/
def scalarResDeriv (A : X →L[ℂ] X) (s : ℝ) (x : X) (y : StrongDual ℂ X) (θ : ℝ) : ℂ :=
  -(Complex.I * (((1 + s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
    y ((resolvent A (((1 + s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2) x)

theorem hasDerivAt_scalarRes {A : X →L[ℂ] X} (hfin : FiniteK A) {s : ℝ} (hs : 0 < s)
    (x : X) (y : StrongDual ℂ X) (θ : ℝ) :
    HasDerivAt (scalarRes A s x y) (scalarResDeriv A s x y θ) θ := by
  let z : ℝ → ℂ := fun t => ((1 + s : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have hz_mem : z θ ∈ resolventSet ℂ A := by
    have hnorm : 1 < ‖z θ‖ := by
      dsimp [z]
      rw [norm_mul, Complex.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
      linarith
    exact hfin.regular ⟨z θ, hnorm⟩
  have hz_deriv : HasDerivAt z (Complex.I * z θ) θ := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ :=
      (Complex.hasDerivAt_exp _).comp θ h1
    have h3 := h2.const_mul ((1 + s : ℝ) : ℂ)
    refine h3.congr_deriv ?_
    dsimp [z]; ring
  let L : (X →L[ℂ] X) →L[ℂ] ℂ := y.comp (ContinuousLinearMap.apply ℂ X x)
  have hscalar_c : HasDerivAt (fun w : ℂ => L (resolvent A w))
      (L (-(resolvent A (z θ) ^ 2))) (z θ) :=
    L.hasFDerivAt.comp_hasDerivAt (z θ) (hasDerivAt_resolvent_const_left hz_mem)
  have hcomp : HasDerivAt (fun t : ℝ => L (resolvent A (z t)))
      ((Complex.I * z θ) • L (-(resolvent A (z θ) ^ 2))) θ :=
    hscalar_c.scomp θ hz_deriv
  refine hcomp.congr_deriv ?_
  rw [map_neg, smul_eq_mul]
  change Complex.I * z θ * -(y ((resolvent A (z θ) ^ 2) x)) = scalarResDeriv A s x y θ
  dsimp [scalarResDeriv, z]
  ring

theorem continuous_scalarRes {A : X →L[ℂ] X} (hfin : FiniteK A) {s : ℝ} (hs : 0 < s)
    (x : X) (y : StrongDual ℂ X) :
    Continuous (scalarRes A s x y) :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_scalarRes hfin hs x y θ).continuousAt

theorem continuous_scalarResDeriv {A : X →L[ℂ] X} (hfin : FiniteK A) {s : ℝ} (hs : 0 < s)
    (x : X) (y : StrongDual ℂ X) :
    Continuous (scalarResDeriv A s x y) := by
  let z : ℝ → ℂ := fun t => ((1 + s : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have hz_cont : Continuous z :=
    continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hres_cont : Continuous (fun t : ℝ => resolvent A (z t)) := by
    refine continuous_iff_continuousAt.mpr fun θ => ?_
    have hnorm : 1 < ‖z θ‖ := by
      dsimp [z]
      rw [norm_mul, Complex.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
      linarith
    have hmem : z θ ∈ resolventSet ℂ A := hfin.regular ⟨z θ, hnorm⟩
    exact (hasDerivAt_resolvent_const_left hmem).continuousAt.comp
      hz_cont.continuousAt
  let L : (X →L[ℂ] X) →L[ℂ] ℂ := y.comp (ContinuousLinearMap.apply ℂ X x)
  have hsq_cont : Continuous (fun t : ℝ => L (resolvent A (z t) ^ 2)) :=
    L.continuous.comp (hres_cont.pow 2)
  exact ((continuous_const.mul hz_cont).neg).mul hsq_cont

omit [CompleteSpace X] in
theorem scalarRes_periodic (A : X →L[ℂ] X) (s : ℝ) (x : X) (y : StrongDual ℂ X) :
    Function.Periodic (scalarRes A s x y) (2 * π) := by
  intro θ
  unfold scalarRes
  have hexp : Complex.exp (((θ + 2 * π : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp]

omit [CompleteSpace X] in
theorem scalarResDeriv_periodic (A : X →L[ℂ] X) (s : ℝ) (x : X) (y : StrongDual ℂ X) :
    Function.Periodic (scalarResDeriv A s x y) (2 * π) := by
  intro θ
  unfold scalarResDeriv
  have hexp : Complex.exp (((θ + 2 * π : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp]

omit [CompleteSpace X] in
private theorem inverse_one_sub_smul_eq (A : X →L[ℂ] X) {w : ℂ} (hw : w ≠ 0) :
    Ring.inverse (1 - w • A) = w⁻¹ • resolvent A w⁻¹ := by
  simpa [Units.smul_def, resolvent] using
    (spectrum.units_smul_resolvent_self (a := A) (r := Units.mk0 w⁻¹ (inv_ne_zero hw))).symm

/-- Cauchy Fourier recovery of `y (A^n x)` from `scalarRes A s x y`. -/
theorem fourier_coeff_eq {A : X →L[ℂ] X} (hfin : FiniteK A) {s : ℝ} (hs : 0 < s)
    (n : ℕ) (x : X) (y : StrongDual ℂ X) :
    y ((A ^ n) x) = (((1 + s : ℝ) : ℂ) ^ (n + 1) / ((2 * π : ℝ) : ℂ)) *
      ∫ θ in (0 : ℝ)..2 * π,
        Complex.exp (((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) * scalarRes A s x y θ := by
  set R : ℝ := 1 + s
  have hR_gt : 1 < R := by dsimp [R]; linarith
  have hR_pos : 0 < R := by linarith
  let r : ℝ≥0 := ⟨R⁻¹, by positivity⟩
  have hr_pos : 0 < r := show (0 : ℝ) < R⁻¹ by positivity
  have hspec : spectralRadius ℂ A < ENNReal.ofReal R := by
    refine hfin.radius_le.trans_lt ?_
    simpa using (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hR_gt
  have hl : (r : ℝ≥0∞) < (spectralRadius ℂ A)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal R⁻¹ < _
    rwa [ENNReal.ofReal_inv_of_pos hR_pos, ENNReal.inv_lt_inv]
  have hps := (hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ A).hasFPowerSeriesAt.eq_formalMultilinearSeries
    ((differentiableOn_inverse_one_sub_smul hl).hasFPowerSeriesOnBall hr_pos).hasFPowerSeriesAt
  have hAn : A ^ n = (2 * π * Complex.I : ℂ)⁻¹ •
      ∮ w in C(0, (r : ℝ)), (w⁻¹ ^ n • w⁻¹ • Ring.inverse (1 - w • A)) := by
    have hcoeff := congrArg (fun p : FormalMultilinearSeries ℂ ℂ (X →L[ℂ] X) => p n (fun _ => 1)) hps
    simp only [one_smul, cauchyPowerSeries_apply, ContinuousMultilinearMap.mkPiRing_apply,
      Finset.prod_const_one, sub_zero] at hcoeff
    simpa [circleIntegral, smul_smul] using hcoeff
  have hAn_int : A ^ n = (((R : ℂ) ^ (n + 1)) / ((2 * π : ℝ) : ℂ)) •
      ∫ φ in (0 : ℝ)..2 * π,
        Complex.exp (-(((n + 1 : ℕ) : ℂ) * (φ : ℂ) * Complex.I)) •
          resolvent A ((R : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)) := by
    rw [hAn, circleIntegral]
    have hcongr : ∀ φ : ℝ,
        deriv (circleMap 0 (r : ℝ)) φ •
          ((circleMap 0 (r : ℝ) φ)⁻¹ ^ n • (circleMap 0 (r : ℝ) φ)⁻¹ •
            Ring.inverse (1 - circleMap 0 (r : ℝ) φ • A)) =
        (Complex.I * (R : ℂ) ^ (n + 1)) •
          (Complex.exp (-(((n + 1 : ℕ) : ℂ) * (φ : ℂ) * Complex.I)) •
            resolvent A ((R : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I))) := by
      intro φ
      set w := circleMap 0 (r : ℝ) φ
      have hw_eq : w = ((R⁻¹ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
        simp only [w, circleMap, zero_add]; rfl
      have hw_ne : w ≠ 0 := by
        rw [hw_eq]
        exact mul_ne_zero (by exact_mod_cast (inv_ne_zero hR_pos.ne')) (Complex.exp_ne_zero _)
      have hderiv : deriv (circleMap 0 (r : ℝ)) φ = w * Complex.I := by rw [deriv_circleMap]
      have hwinv : w⁻¹ = (R : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I) := by
        rw [hw_eq, mul_inv, Complex.ofReal_inv, inv_inv, ← Complex.exp_neg]
        congr 2; ring
      rw [hderiv, inverse_one_sub_smul_eq A hw_ne, smul_smul, smul_smul, smul_smul, smul_smul, hwinv]
      congr 1
      have hww : w * ((R : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)) = 1 := by
        rw [← hwinv, mul_inv_cancel₀ hw_ne]
      have hexp_pow : (Complex.exp (-(φ : ℂ) * Complex.I)) ^ (n + 1) =
          Complex.exp (-(((n + 1 : ℕ) : ℂ) * (φ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_natCast_mul]; congr 1; ring
      calc
        w * Complex.I * ((R : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)) ^ n *
            ((R : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)) *
            ((R : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I))
            = Complex.I * (w * ((R : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I))) *
              (((R : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)) ^ (n + 1)) := by
                rw [pow_succ]; ring
        _ = Complex.I * 1 * ((R : ℂ) ^ (n + 1) * (Complex.exp (-(φ : ℂ) * Complex.I)) ^ (n + 1)) := by
                rw [hww, mul_pow]
        _ = Complex.I * (R : ℂ) ^ (n + 1) *
              Complex.exp (-(((n + 1 : ℕ) : ℂ) * (φ : ℂ) * Complex.I)) := by
                rw [hexp_pow]; ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_smul, smul_smul]
    congr 1
    have h2pi : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos pi_pos).ne'
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp [h2pi, hI]
  let L : (X →L[ℂ] X) →L[ℂ] ℂ := y.comp (ContinuousLinearMap.apply ℂ X x)
  have hint_op : IntervalIntegrable
      (fun φ : ℝ => Complex.exp (-(((n + 1 : ℕ) : ℂ) * (φ : ℂ) * Complex.I)) •
        resolvent A ((R : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I))) volume 0 (2 * π) := by
    apply Continuous.intervalIntegrable
    refine (Complex.continuous_exp.comp ?_).smul ?_
    · exact ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg
    · let zφ : ℝ → ℂ := fun φ => (R : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)
      have hzφ_cont : Continuous zφ :=
        continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg).mul continuous_const))
      refine continuous_iff_continuousAt.mpr fun φ => ?_
      have hnorm : 1 < ‖zφ φ‖ := by
        dsimp [zφ]
        rw [norm_mul, Complex.norm_of_nonneg hR_pos.le,
          show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hR_gt
      have hmem : zφ φ ∈ resolventSet ℂ A := hfin.regular ⟨zφ φ, hnorm⟩
      exact (hasDerivAt_resolvent_const_left hmem).continuousAt.comp hzφ_cont.continuousAt
  have hLy := congrArg L hAn_int
  rw [map_smul, smul_eq_mul, ← L.intervalIntegral_comp_comm hint_op] at hLy
  have hsubst : ∫ φ in (0 : ℝ)..2 * π,
      L (Complex.exp (-(((n + 1 : ℕ) : ℂ) * (φ : ℂ) * Complex.I)) •
        resolvent A ((R : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I))) =
      ∫ θ in (0 : ℝ)..2 * π,
        Complex.exp (((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) * scalarRes A s x y θ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun φ : ℝ => L (Complex.exp (-(((n + 1 : ℕ) : ℂ) * (φ : ℂ) * Complex.I)) •
        resolvent A ((R : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)))) (2 * π) (a := (0 : ℝ)) (b := 2 * π)
    simp only [sub_self, sub_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [map_smul, smul_eq_mul]
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, scalarRes, R]
    have h1 : Complex.exp (-((2 * π - θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      have : -((2 * π - θ : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I - 2 * π * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    have h2 : Complex.exp (-(((n + 1 : ℕ) : ℂ) * ((2 * π - θ : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) := by
      have : -(((n + 1 : ℕ) : ℂ) * ((2 * π - θ : ℝ) : ℂ) * Complex.I) =
          (((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) -
            ((n + 1 : ℕ) : ℂ) * (2 * π * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_sub, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, div_one]
    rw [h1, h2]
  rw [hsubst] at hLy
  exact hLy

/-- Equation (9): integration by parts gives
`‖y (A^n x)‖ ≤ ((1 + s)^(n + 1) / (n + 1)) * (1 / (2 π)) * ∫_0^{2π} ‖f'(θ)‖ dθ`. -/
theorem fourier_deriv_bound {A : X →L[ℂ] X} (hfin : FiniteK A) {s : ℝ} (hs : 0 < s)
    (n : ℕ) (x : X) (y : StrongDual ℂ X) :
    ‖y ((A ^ n) x)‖ ≤ ((1 + s) ^ (n + 1) / ((n : ℝ) + 1)) *
      ((1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, ‖scalarResDeriv A s x y θ‖) := by
  set c : ℂ := Complex.I * ((n + 1 : ℕ) : ℂ)
  have hc_ne : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (by positivity)
  have hc_norm : ‖c‖ = (n : ℝ) + 1 := by
    dsimp [c]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
    push_cast; rfl
  let g : ℝ → ℂ := fun θ => Complex.exp (((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) / c
  let g' : ℝ → ℂ := fun θ => Complex.exp (((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)
  have hg_deriv : ∀ θ : ℝ, HasDerivAt g (g' θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ => ((n + 1 : ℕ) : ℂ) * (t : ℂ) * Complex.I) c θ := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((n + 1 : ℕ) : ℂ)).mul_const Complex.I
      refine this.congr_deriv ?_
      dsimp [c]; ring
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (((n + 1 : ℕ) : ℂ) * (t : ℂ) * Complex.I))
        (g' θ * c) θ := (Complex.hasDerivAt_exp _).comp θ h1
    have h3 := h2.div_const c
    refine h3.congr_deriv ?_
    exact mul_div_cancel_right₀ _ hc_ne
  have hibp : ∫ θ in (0 : ℝ)..2 * π, g' θ * scalarRes A s x y θ =
      -(∫ θ in (0 : ℝ)..2 * π, scalarResDeriv A s x y θ * g θ) := by
    have hprod : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun t => scalarRes A s x y t * g t)
          (scalarResDeriv A s x y θ * g θ + scalarRes A s x y θ * g' θ) θ :=
      fun θ _ => (hasDerivAt_scalarRes hfin hs x y θ).mul (hg_deriv θ)
    have hcont1 : Continuous (fun θ => scalarResDeriv A s x y θ * g θ) :=
      (continuous_scalarResDeriv hfin hs x y).mul
        ((Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).div_const c)
    have hcont2 : Continuous (fun θ => scalarRes A s x y θ * g' θ) :=
      (continuous_scalarRes hfin hs x y).mul
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod
      ((hcont1.add hcont2).intervalIntegrable 0 (2 * π))
    have hper_f : scalarRes A s x y (2 * π) = scalarRes A s x y 0 := by
      simpa using scalarRes_periodic A s x y 0
    have hper_g : g (2 * π) = g 0 := by
      dsimp [g]
      have hexp : Complex.exp (((n + 1 : ℕ) : ℂ) * ((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [mul_assoc, Complex.exp_natCast_mul]
        have : ((2 * π : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I := by push_cast; ring
        rw [this, Complex.exp_two_pi_mul_I, one_pow]
      rw [hexp]; simp
    rw [hper_f, hper_g, sub_self,
      intervalIntegral.integral_add (hcont1.intervalIntegrable 0 (2 * π))
        (hcont2.intervalIntegrable 0 (2 * π))] at hftc
    have hcomm : ∫ θ in (0 : ℝ)..2 * π, g' θ * scalarRes A s x y θ =
        ∫ θ in (0 : ℝ)..2 * π, scalarRes A s x y θ * g' θ :=
      intervalIntegral.integral_congr fun θ _ => mul_comm _ _
    rw [hcomm]
    exact eq_neg_of_add_eq_zero_right hftc
  rw [fourier_coeff_eq hfin hs n x y, hibp, norm_mul, norm_neg, norm_div, norm_pow,
    Complex.norm_of_nonneg (by linarith), Complex.norm_of_nonneg (by positivity)]
  have hnorm_int : ‖∫ θ in (0 : ℝ)..2 * π, scalarResDeriv A s x y θ * g θ‖ ≤
      (1 / ((n : ℝ) + 1)) * ∫ θ in (0 : ℝ)..2 * π, ‖scalarResDeriv A s x y θ‖ := by
    have hle : ‖∫ θ in (0 : ℝ)..2 * π, scalarResDeriv A s x y θ * g θ‖ ≤
        ∫ θ in (0 : ℝ)..2 * π, ‖scalarResDeriv A s x y θ * g θ‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by positivity)
    refine hle.trans_eq ?_
    have hterm : ∀ θ : ℝ, ‖scalarResDeriv A s x y θ * g θ‖ =
        (1 / ((n : ℝ) + 1)) * ‖scalarResDeriv A s x y θ‖ := by
      intro θ
      rw [norm_mul]
      have hg_norm : ‖g θ‖ = 1 / ((n : ℝ) + 1) := by
        dsimp [g]
        rw [norm_div, hc_norm]
        have hexp_n : ‖Complex.exp (((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
          have : (((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) =
              ((((n + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp_n]
      rw [hg_norm, mul_comm]
    simp_rw [hterm]
    exact intervalIntegral.integral_const_mul _ _
  calc
    (1 + s) ^ (n + 1) / (2 * π) * ‖∫ θ in (0 : ℝ)..2 * π, scalarResDeriv A s x y θ * g θ‖
        ≤ (1 + s) ^ (n + 1) / (2 * π) *
            ((1 / ((n : ℝ) + 1)) * ∫ θ in (0 : ℝ)..2 * π, ‖scalarResDeriv A s x y θ‖) :=
          mul_le_mul_of_nonneg_left hnorm_int (by positivity)
    _ = ((1 + s) ^ (n + 1) / ((n : ℝ) + 1)) *
          ((1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, ‖scalarResDeriv A s x y θ‖) := by ring

/-- `(1 + 1/(n+1))^(n+1) ≤ exp 1`. -/
theorem one_add_inv_pow_le_exp (n : ℕ) :
    (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) ≤ Real.exp 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 1 + 1 / ((n : ℝ) + 1) ≤ Real.exp (1 / ((n : ℝ) + 1)) := by
    have := Real.add_one_le_exp (1 / ((n : ℝ) + 1))
    linarith
  calc
    (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1)
        ≤ (Real.exp (1 / ((n : ℝ) + 1))) ^ (n + 1) := pow_le_pow_left₀ (by positivity) h1 _
    _ = Real.exp (((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1))) := (Real.exp_natCast_mul _ _).symm
    _ = Real.exp 1 := by congr 1; push_cast; field_simp [hn.ne']

end ResolventCurve

section HilbertFactorization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Section 4 bilinear derivative factorization on a Hilbert space:
for `y_dual = InnerProductSpace.toDual ℂ H y`,
`‖scalarResDeriv T s x y_dual θ‖ ≤ (1 + s) * ‖resolvent T z x‖ * ‖resolvent (adjoint T) (conj z) y‖`. -/
theorem norm_scalarResDeriv_hilbert_le {T : H →L[ℂ] H} {K : ℝ} (hT : HasKreissBound T K)
    {s : ℝ} (hs : 0 < s) (x y : H) (θ : ℝ) :
    let z : ℂ := ((1 + s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    ‖scalarResDeriv T s x (InnerProductSpace.toDual ℂ H y) θ‖ ≤
      (1 + s) * ‖resolvent T z x‖ * ‖resolvent (ContinuousLinearMap.adjoint T) (starRingEnd ℂ z) y‖ := by
  intro z
  have hz_norm : ‖z‖ = 1 + s := by
    dsimp [z]
    rw [norm_mul, Complex.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
  have hzc_mem : starRingEnd ℂ (starRingEnd ℂ z) ∈ resolventSet ℂ T := by
    rw [starRingEnd_self_apply]
    exact hT.mem_resolventSet (by rw [hz_norm]; linarith)
  have hadj_res := (resolvent_adjoint hzc_mem).2
  rw [starRingEnd_self_apply] at hadj_res
  unfold scalarResDeriv
  rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul]
  change ‖z‖ * ‖⟪y, (resolvent T z ^ 2) x⟫_ℂ‖ ≤ _
  rw [hz_norm, pow_two]
  have hsq : ((resolvent T z * resolvent T z) x) = resolvent T z (resolvent T z x) := rfl
  rw [hsq, ← ContinuousLinearMap.adjoint_inner_left, ← hadj_res]
  have hcs := @norm_inner_le_norm ℂ H _ _ _
    (resolvent (ContinuousLinearMap.adjoint T) (starRingEnd ℂ z) y) (resolvent T z x)
  calc
    (1 + s) * ‖⟪resolvent (ContinuousLinearMap.adjoint T) (starRingEnd ℂ z) y, resolvent T z x⟫_ℂ‖
        ≤ (1 + s) * (‖resolvent (ContinuousLinearMap.adjoint T) (starRingEnd ℂ z) y‖ * ‖resolvent T z x‖) :=
          mul_le_mul_of_nonneg_left hcs (by linarith)
    _ = (1 + s) * ‖resolvent T z x‖ *
          ‖resolvent (ContinuousLinearMap.adjoint T) (starRingEnd ℂ z) y‖ := by ring

end HilbertFactorization

end ExactKreiss
