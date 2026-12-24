/- Reading edition
Proves the Ramanujan differential equations for E2, E4, E6 by showing each defect is a
low-weight invariant form vanishing at the cusp, then deduces analyticity and nonconstancy
facts for j along arcs.
-/

import Mathlib
import P.AdditionalResults.M.ModularDefectAndFinitenessStatements
import P.AdditionalResults.U.UltrapowerModularRankReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open UpperHalfPlane hiding I
open Real Complex Filter Topology ModularForm
open scoped MatrixGroups ModularForm Manifold

namespace ModularFiniteness.Z.RamanujanArcInputs

noncomputable section

theorem hasDerivAt_qParam (z : ℂ) :
    HasDerivAt (Function.Periodic.qParam 1) (2 * π * I * Function.Periodic.qParam 1 z) z := by
  have h2 : HasDerivAt (fun w : ℂ => cexp (2 * π * I * w / ((1 : ℝ) : ℂ)))
      (cexp (2 * π * I * z / ((1 : ℝ) : ℂ)) * (2 * π * I * 1 / ((1 : ℝ) : ℂ))) z :=
    (((hasDerivAt_id z).const_mul (2 * π * I)).div_const _).cexp
  refine h2.congr_deriv ?_
  simp only [Function.Periodic.qParam, ofReal_one, div_one, mul_one]
  ring

theorem two_pi_I_ne_zero2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]

theorem normalizedDeriv_eq_cusp_deriv {f : ℍ → ℂ} (hper : Function.Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) (τ : ℍ) :
    Derivative.normalizedDerivOfComplex f τ =
      deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) * Function.Periodic.qParam 1 τ := by
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have heq : (f ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)] (cuspFunction 1 f ∘ Function.Periodic.qParam 1) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    have hw' : ((ofComplex w : ℍ) : ℂ) = w := by rw [ofComplex_apply_of_im_pos hw]
    have h1 := eq_cuspFunction (f := f) (ofComplex w) one_ne_zero hper
    rw [hw'] at h1
    exact h1.symm
  have hd := ((hdiff _ hq).hasDerivAt.comp (τ : ℂ) (hasDerivAt_qParam τ)).congr_of_eventuallyEq heq
  rw [Derivative.normalizedDerivOfComplex, hd.deriv]
  rw [show (2 * π * I)⁻¹ * (deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) *
      (2 * π * I * Function.Periodic.qParam 1 τ)) = deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 τ) *
      Function.Periodic.qParam 1 τ * ((2 * π * I)⁻¹ * (2 * π * I)) by ring,
    inv_mul_cancel₀ two_pi_I_ne_zero2, mul_one]

theorem analyticAt_cuspFunction_zero2 {f : ℍ → ℂ}
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) :
    AnalyticAt ℂ (cuspFunction 1 f) 0 :=
  DifferentiableOn.analyticAt
    (fun q hq => (hdiff q (mem_ball_zero_iff.mp hq)).differentiableWithinAt)
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)

theorem tendsto_normalizedDeriv_zero {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) :
    Tendsto (Derivative.normalizedDerivOfComplex f) atImInfty (𝓝 0) := by
  have hc : ContinuousAt (deriv (cuspFunction 1 f)) 0 :=
    (analyticAt_cuspFunction_zero2 hdiff).deriv.continuousAt
  have hq := qParam_tendsto_atImInfty (h := 1) one_pos
  have h3 := (hc.tendsto.comp hq).mul hq
  rw [mul_zero] at h3
  exact h3.congr (fun τ => (normalizedDeriv_eq_cusp_deriv hper hdiff τ).symm)

theorem tendsto_cuspFunction_zero {f : ℍ → ℂ}
    (hper : Function.Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hdiff : ∀ q : ℂ, ‖q‖ < 1 → DifferentiableAt ℂ (cuspFunction 1 f) q) :
    Tendsto f atImInfty (𝓝 (cuspFunction 1 f 0)) :=
  ((analyticAt_cuspFunction_zero2 hdiff).continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
    (fun τ => eq_cuspFunction τ one_ne_zero hper)

theorem e2_periodic : Function.Periodic (EisensteinSeries.E2 ∘ ofComplex) ((1 : ℝ) : ℂ) := by
  intro w
  rw [ofReal_one]
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + 1).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw]
    rw [EisensteinSeries.E2_eq_tsum_cexp, EisensteinSeries.E2_eq_tsum_cexp]
    have h : cexp (2 * π * I * ((⟨w + 1, hw1⟩ : ℍ) : ℂ)) = cexp (2 * π * I * ((⟨w, hw⟩ : ℍ) : ℂ)) := by
      change cexp (2 * π * I * (w + 1)) = cexp (2 * π * I * w)
      rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [h]
  · have hw1 : (w + 1).im ≤ 0 := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos hw1,
      ofComplex_apply_of_im_nonpos (not_lt.mp hw)]

theorem e2_cusp_differentiable (q : ℂ) (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (cuspFunction 1 EisensteinSeries.E2) q :=
  differentiableAt_cuspFunction one_pos e2_periodic E2_mdifferentiable
    EisensteinSeries.isBoundedAtImInfty_E2 hq

theorem e2_cusp_value_one : cuspFunction 1 EisensteinSeries.E2 0 = 1 := by
  have hs : ∀ τ : ℍ, HasSum (fun m : ℕ => (if m = 0 then (1 : ℂ) else
      -24 * (ArithmeticFunction.sigma 1 m : ℂ)) • Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (EisensteinSeries.E2 τ) := fun τ => by
    simpa only [Function.Periodic.qParam, ofReal_one, div_one] using
      EisensteinSeries.hasSum_qExpansion_E2 τ
  have h := (hasFPowerSeriesOnBall_cuspFunction one_pos (analyticAt_cuspFunction_zero2 e2_cusp_differentiable) hs).coeff_zero
    (fun _ => 0)
  rw [← h]
  simp

theorem modularForm_periodic {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    Function.Periodic ((f : ℍ → ℂ) ∘ ofComplex) ((1 : ℝ) : ℂ) :=
  SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL

theorem modularForm_cusp_differentiable {k : ℤ} (f : ModularForm 𝒮ℒ k) (q : ℂ) (hq : ‖q‖ < 1) :
    DifferentiableAt ℂ (cuspFunction 1 f) q :=
  ModularFormClass.differentiableAt_cuspFunction f one_pos one_mem_strictPeriods_SL hq

theorem eisenstein_cusp_value_one {k : ℕ} (hk : 3 ≤ k) (hkBound6 : Even k) : cuspFunction 1 (E hk) 0 = 1 := by
  rw [UpperHalfPlane.cuspFunction_apply_zero one_pos (analyticAt_cuspFunction_zero2 (modularForm_cusp_differentiable _)) (modularForm_periodic _),
    ← UpperHalfPlane.qExpansion_coeff_zero one_pos (analyticAt_cuspFunction_zero2 (modularForm_cusp_differentiable _)) (modularForm_periodic _)]
  exact EisensteinSeries.E_qExpansion_coeff_zero hk hkBound6

theorem eq_zero_of_low_weight_cuspidal {k : ℤ} (hk : k < 12) (g : ℍ → ℂ)
    (hinv : ∀ γ : SL(2, ℤ), g ∣[k] γ = g) (hg : MDiff g) (hlim : Tendsto g atImInfty (𝓝 0)) :
    g = 0 := by
  let f : ModularForm 𝒮ℒ k :=
    { toFun := g
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hinv γ
      holo' := hg
      bdd_at_cusps' := fun {c} hc => by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hinv γ]
        exact hlim.isBigO_one ℝ }
  have hper := modularForm_periodic f
  have han := analyticAt_cuspFunction_zero2 (modularForm_cusp_differentiable f)
  have h0 : (qExpansion 1 f).coeff 0 = 0 := by
    rw [UpperHalfPlane.qExpansion_coeff_zero one_pos han hper]
    exact IsZeroAtImInfty.valueAtInfty_eq_zero hlim
  have hc : ModularForm.toCuspForm f h0 = 0 :=
    rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk) _
  funext z
  have h1 := congrArg (fun F : CuspForm 𝒮ℒ k => F z) hc
  have h2 : f z = 0 := by simpa using h1
  exact h2

theorem hWeightSet2 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring


theorem hasDerivAt_D2 (γ : SL(2, ℤ)) (z : ℍ) :
    HasDerivAt (EisensteinSeries.D2 γ ∘ ofComplex)
      (2 * π * I * (γ 1 0 : ℂ) * (-((γ 1 0 : ℂ) * ((denom γ z) ^ 2)⁻¹))) z := by
  have h := hasDerivAt_denom_zpow (γ : GL (Fin 2) ℝ) (-1) z
  simp at h
  have h' := h.const_mul (2 * π * I * (γ 1 0 : ℂ))
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  simp only [Function.comp_apply, EisensteinSeries.D2, ofComplex_apply_of_im_pos hw]
  rw [div_eq_mul_inv]

theorem modularForm_slash_eq {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) : (⇑f : ℍ → ℂ) ∣[k] γ = ⇑f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ ⟨γ, rfl⟩

theorem modularForm_transform2 {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) (z : ℍ) :
    f (γ • z) * denom γ z ^ (-k) = f z := by
  have h := congrFun (modularForm_slash_eq f γ) z
  rwa [SL_slash_apply] at h

def ramanujanE2 : ℍ → ℂ := fun τ =>
  Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ - (EisensteinSeries.E2 τ ^ 2 - E₄ τ) / 12

def ramanujanE4 : ℍ → ℂ := fun τ =>
  Derivative.normalizedDerivOfComplex (⇑E₄) τ - 4 * 12⁻¹ * EisensteinSeries.E2 τ * E₄ τ + E₆ τ / 3

def ramanujanE6 : ℍ → ℂ := fun τ =>
  Derivative.normalizedDerivOfComplex (⇑E₆) τ - 6 * 12⁻¹ * EisensteinSeries.E2 τ * E₆ τ + E₄ τ ^ 2 / 2

theorem ramanujan_transform {d c e2 eCoeff hDenomInv A B DiagonalAbsoluteValueEstimates : ℂ} (hd : d ≠ 0)
    (h1 : B * (d ^ 2)⁻¹ = e2 - 1 / (2 * (π ^ 2 / 6)) * (2 * π * I * c / d))
    (h2 : eCoeff - 1 / (2 * (π ^ 2 / 6)) * ((2 * π * I)⁻¹ * (2 * π * I * c * -(c * (d ^ 2)⁻¹))) =
      A * (d ^ 4)⁻¹ - 2 * (2 * π * I)⁻¹ * (c / d) * (e2 - 1 / (2 * (π ^ 2 / 6)) * (2 * π * I * c / d)))
    (h3 : DiagonalAbsoluteValueEstimates * (d ^ 4)⁻¹ = hDenomInv) :
    (A - (B ^ 2 - DiagonalAbsoluteValueEstimates) / 12) * (d ^ 4)⁻¹ = eCoeff - (e2 ^ 2 - hDenomInv) / 12 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (A - (B ^ 2 - DiagonalAbsoluteValueEstimates) / 12) * (d ^ 4)⁻¹ = A * (d ^ 4)⁻¹ - (B * (d ^ 2)⁻¹) ^ 2 / 12
    + DiagonalAbsoluteValueEstimates * (d ^ 4)⁻¹ / 12 by ring, h1, sub_eq_iff_eq_add.mp h2.symm, h3]
  field_simp
  ring_nf
  simp only [I_sq, hWeightSet2]
  ring

theorem e2_defect_slash_invariant (γ : SL(2, ℤ)) : ramanujanE2 ∣[(4 : ℤ)] γ = ramanujanE2 := by
  funext z
  rw [SL_slash_apply]
  have hDenomNeZero : denom γ z ≠ 0 := denom_ne_zero _ _
  have h1 := congrFun (EisensteinSeries.E2_slash_action γ) z
  rw [SL_slash_apply] at h1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2] at h1
  have h2 := congrFun (Derivative.normalizedDerivOfComplex_SL_slash (k := 2) E2_mdifferentiable
    (γ := γ)) z
  have hL : Derivative.normalizedDerivOfComplex (EisensteinSeries.E2 ∣[(2 : ℤ)] γ) z =
      Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z - (1 / (2 * riemannZeta 2)) *
        ((2 * π * I)⁻¹ * (2 * π * I * (γ 1 0 : ℂ) * (-((γ 1 0 : ℂ) * ((denom γ z) ^ 2)⁻¹)))) := by
    rw [EisensteinSeries.E2_slash_action γ]
    have hE := (mdifferentiableAt_iff.mp (E2_mdifferentiable z)).hasDerivAt
    have hh := hE.sub ((hasDerivAt_D2 γ z).const_mul (1 / (2 * riemannZeta 2)))
    have hd : deriv ((EisensteinSeries.E2 - (1 / (2 * riemannZeta 2)) • EisensteinSeries.D2 γ) ∘
        ofComplex) (z : ℂ) = deriv (EisensteinSeries.E2 ∘ ofComplex) (z : ℂ) - 1 / (2 * riemannZeta 2) *
        (2 * π * I * (γ 1 0 : ℂ) * (-((γ 1 0 : ℂ) * ((denom γ z) ^ 2)⁻¹))) := hh.deriv
    simp only [Derivative.normalizedDerivOfComplex]
    rw [hd]
    ring
  rw [hL, EisensteinSeries.E2_slash_action γ, Pi.sub_apply, SL_slash_apply] at h2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2] at h2
  have h3 := modularForm_transform2 E₄ γ z
  rw [riemannZeta_two] at h1 h2
  have e2 : denom γ z ^ (-2 : ℤ) = ((denom γ z) ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  have hDenomInv : denom γ z ^ (-4 : ℤ) = ((denom γ z) ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have hDenomNegPow : denom γ z ^ (-(2 + 2) : ℤ) = ((denom γ z) ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  rw [e2] at h1
  rw [hDenomNegPow] at h2
  rw [hDenomInv] at h3 ⊢
  push_cast at h2
  unfold ramanujanE2
  exact ramanujan_transform (c := ((γ 1 0 : ℤ) : ℂ)) hDenomNeZero (by linear_combination h1) (by linear_combination h2) (by linear_combination h3)

theorem e4_defect_slash_invariant (γ : SL(2, ℤ)) : ramanujanE4 ∣[(6 : ℤ)] γ = ramanujanE4 := by
  funext z
  rw [SL_slash_apply]
  have hs := congrFun (Derivative.serreDerivative_slash_invariant (k := ((4 : ℕ) : ℤ))
    (ModularFormClass.holo E₄) (γ := γ) (modularForm_slash_eq E₄ γ)) z
  rw [SL_slash_apply, Derivative.serreDerivative_apply, Derivative.serreDerivative_apply] at hs
  have hEisensteinSixTransform := modularForm_transform2 E₆ γ z
  unfold ramanujanE4
  push_cast at hs hEisensteinSixTransform ⊢
  norm_num at hs hEisensteinSixTransform ⊢
  linear_combination hs + hEisensteinSixTransform / 3

theorem e2_defect_mdiff : MDiff ramanujanE2 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have a := UpperHalfPlane.mdifferentiable_iff.mp (Derivative.normalizedDerivOfComplex_mdifferentiable E2_mdifferentiable)
  have b := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have c := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  exact a.sub (((b.pow 2).sub c).div_const 12)

theorem tendsto_e2_one : Tendsto EisensteinSeries.E2 atImInfty (𝓝 1) := by
  have h := tendsto_cuspFunction_zero e2_periodic e2_cusp_differentiable
  rwa [e2_cusp_value_one] at h

theorem tendsto_eisenstein_one {k : ℕ} (hk : 3 ≤ k) (hkBound6 : Even k) : Tendsto (⇑(E hk)) atImInfty (𝓝 1) := by
  have h := tendsto_cuspFunction_zero (modularForm_periodic (E hk)) (modularForm_cusp_differentiable (E hk))
  rwa [eisenstein_cusp_value_one hk hkBound6] at h

theorem tendsto_e2_defect_zero : Tendsto ramanujanE2 atImInfty (𝓝 0) := by
  have h := (tendsto_normalizedDeriv_zero e2_periodic e2_cusp_differentiable).sub
    (((tendsto_e2_one.pow 2).sub (tendsto_eisenstein_one (k := 4) (by norm_num) ⟨2, rfl⟩)).div_const 12)
  rw [show (0 : ℂ) = 0 - (1 ^ 2 - 1) / 12 by norm_num]
  exact h

theorem e6_defect_slash_invariant (γ : SL(2, ℤ)) : ramanujanE6 ∣[(8 : ℤ)] γ = ramanujanE6 := by
  funext z
  rw [SL_slash_apply]
  have hs := congrFun (Derivative.serreDerivative_slash_invariant (k := ((6 : ℕ) : ℤ))
    (ModularFormClass.holo E₆) (γ := γ) (modularForm_slash_eq E₆ γ)) z
  rw [SL_slash_apply, Derivative.serreDerivative_apply, Derivative.serreDerivative_apply] at hs
  have h4 := modularForm_transform2 E₄ γ z
  unfold ramanujanE6
  push_cast at hs h4 ⊢
  norm_num at hs h4 ⊢
  have hSquareEq2 := congrArg (fun x : ℂ => x ^ 2) h4
  linear_combination hs + hSquareEq2 / 2

theorem e4_defect_mdiff : MDiff ramanujanE4 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have a := UpperHalfPlane.mdifferentiable_iff.mp
    (Derivative.normalizedDerivOfComplex_mdifferentiable (ModularFormClass.holo E₄))
  have b := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have c := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have e := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)
  exact (a.sub ((b.const_mul (4 * 12⁻¹)).mul c)).add (e.div_const 3)

theorem e6_defect_mdiff : MDiff ramanujanE6 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have a := UpperHalfPlane.mdifferentiable_iff.mp
    (Derivative.normalizedDerivOfComplex_mdifferentiable (ModularFormClass.holo E₆))
  have b := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have c := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have e := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)
  exact (a.sub ((b.const_mul (6 * 12⁻¹)).mul e)).add ((c.pow 2).div_const 2)

theorem tendsto_e4_one : Tendsto (⇑E₄) atImInfty (𝓝 1) := tendsto_eisenstein_one _ ⟨2, rfl⟩

theorem tendsto_e6_one : Tendsto (⇑E₆) atImInfty (𝓝 1) := tendsto_eisenstein_one _ ⟨3, rfl⟩

theorem tendsto_e4_defect_zero : Tendsto ramanujanE4 atImInfty (𝓝 0) := by
  have h := ((tendsto_normalizedDeriv_zero (modularForm_periodic E₄) (modularForm_cusp_differentiable E₄)).sub
    ((tendsto_e2_one.const_mul (4 * 12⁻¹)).mul tendsto_e4_one)).add (tendsto_e6_one.div_const 3)
  rw [show (0 : ℂ) = 0 - 4 * 12⁻¹ * 1 * 1 + 1 / 3 by norm_num]
  exact h

theorem tendsto_e6_defect_zero : Tendsto ramanujanE6 atImInfty (𝓝 0) := by
  have h := ((tendsto_normalizedDeriv_zero (modularForm_periodic E₆) (modularForm_cusp_differentiable E₆)).sub
    ((tendsto_e2_one.const_mul (6 * 12⁻¹)).mul tendsto_e6_one)).add ((tendsto_e4_one.pow 2).div_const 2)
  rw [show (0 : ℂ) = 0 - 6 * 12⁻¹ * 1 * 1 + 1 ^ 2 / 2 by norm_num]
  exact h

theorem e2_defect_eq_zero : ramanujanE2 = 0 := eq_zero_of_low_weight_cuspidal (k := 4) (by norm_num) ramanujanE2 e2_defect_slash_invariant e2_defect_mdiff tendsto_e2_defect_zero

theorem e4_defect_eq_zero : ramanujanE4 = 0 := eq_zero_of_low_weight_cuspidal (k := 6) (by norm_num) ramanujanE4 e4_defect_slash_invariant e4_defect_mdiff tendsto_e4_defect_zero

theorem e6_defect_eq_zero : ramanujanE6 = 0 := eq_zero_of_low_weight_cuspidal (k := 8) (by norm_num) ramanujanE6 e6_defect_slash_invariant e6_defect_mdiff tendsto_e6_defect_zero

theorem ramanujan_identities : ramanujanIdentities := by
  intro τ
  have a := congrFun e2_defect_eq_zero τ
  have b := congrFun e4_defect_eq_zero τ
  have c := congrFun e6_defect_eq_zero τ
  simp only [ramanujanE2, ramanujanE4, ramanujanE6, Pi.zero_apply] at a b c
  exact ⟨by linear_combination a, by linear_combination b, by linear_combination c⟩

theorem mem_analytic_iff2 (f : OpenUnitInterval → ℂ) :
    f ∈ EntrywiseAnalyticAt ↔ ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : OpenUnitInterval, f t = F t := Iff.rfl

theorem comp_mdiff_mem_analytic {φ : ℍ → ℂ} (hφ : MDiff φ) {z : OpenUnitInterval → ℂ} (hzAnalytic : z ∈ EntrywiseAnalyticAt)
    (hz : ∀ s, 0 < (z s).im) : (fun s => φ ⟨z s, hz s⟩) ∈ EntrywiseAnalyticAt := by
  rw [mem_analytic_iff2] at hzAnalytic ⊢
  obtain ⟨F, hF, hzEqF⟩ := hzAnalytic
  refine ⟨fun u => (φ ∘ ofComplex) (F u), ?_, ?_⟩
  · intro u hu
    have hImPos7 : 0 < (F u).im := by rw [← show z ⟨u, hu⟩ = F u from hzEqF ⟨u, hu⟩]; exact hz _
    have hA : AnalyticAt ℂ (φ ∘ ofComplex) (F u) :=
      (UpperHalfPlane.mdifferentiable_iff.mp hφ).analyticOnNhd isOpen_upperHalfPlaneSet (F u) hImPos7
    exact (hA.restrictScalars (𝕜 := ℝ)).comp (hF u hu)
  · intro t
    simp only [Function.comp_apply]
    rw [← hzEqF t, ofComplex_apply_of_im_pos (hz t)]

theorem arcDeriv_eq_deriv {f : OpenUnitInterval → ℂ} {H : ℝ → ℂ} (hH : ∀ t : OpenUnitInterval, f t = H t) (s : OpenUnitInterval) :
    intervalDeriv f s = deriv H s := by
  unfold intervalDeriv
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [isOpen_Ioo.mem_nhds s.2] with t ht
  rw [extendByZero14, dif_pos ht, hH]

theorem hasDerivAt_comp_analytic {φ : ℍ → ℂ} (hφ : MDiff φ) {F : ℝ → ℂ} {u : ℝ}
    (hF : AnalyticAt ℝ F u) (hImPos7 : 0 < (F u).im) :
    HasDerivAt (fun v => (φ ∘ ofComplex) (F v))
      (2 * π * I * Derivative.normalizedDerivOfComplex φ ⟨F u, hImPos7⟩ * deriv F u) u := by
  have h1 : DifferentiableAt ℂ (φ ∘ ofComplex) (F u) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp (hφ ⟨F u, hImPos7⟩)
  have h2 := h1.hasDerivAt.comp u hF.differentiableAt.hasDerivAt
  have h3 : deriv (φ ∘ ofComplex) (F u) =
      2 * π * I * Derivative.normalizedDerivOfComplex φ ⟨F u, hImPos7⟩ := by
    simp only [Derivative.normalizedDerivOfComplex]
    rw [← mul_assoc, mul_inv_cancel₀ two_pi_I_ne_zero2, one_mul]
  rw [← h3]
  exact h2

theorem arcDeriv_comp_eq {φ : ℍ → ℂ} (hφ : MDiff φ) {z : OpenUnitInterval → ℂ} {F : ℝ → ℂ}
    (hF : AnalyticOnNhd ℝ F (Set.Ioo 0 1)) (hzEqF : ∀ t : OpenUnitInterval, z t = F t) (hz : ∀ s, 0 < (z s).im)
    (s : OpenUnitInterval) :
    intervalDeriv (fun s => φ ⟨z s, hz s⟩) s =
      2 * π * I * Derivative.normalizedDerivOfComplex φ ⟨z s, hz s⟩ * deriv F s := by
  have hH : ∀ t : OpenUnitInterval, φ ⟨z t, hz t⟩ = (φ ∘ ofComplex) (F t) := fun t => by
    simp only [Function.comp_apply]
    rw [← hzEqF t, ofComplex_apply_of_im_pos (hz t)]
  have hFs : 0 < (F s).im := by rw [← hzEqF s]; exact hz s
  rw [arcDeriv_eq_deriv (f := fun s => φ ⟨z s, hz s⟩) (H := fun v => (φ ∘ ofComplex) (F v)) hH s,
    (hasDerivAt_comp_analytic hφ (hF s s.2) hFs).deriv]
  have he : (⟨F s, hFs⟩ : ℍ) = ⟨z s, hz s⟩ := UpperHalfPlane.ext (hzEqF s).symm
  rw [he]

theorem e4_cube_sub_e6_sq_ne_zero3 (τ : ℍ) : E₄ τ ^ 3 - E₆ τ ^ 2 ≠ 0 := fun h =>
  discriminant_ne_zero τ (by rw [discriminant_eq_E₄_cube_sub_E₆_sq, h, zero_div])

theorem jScaled_eq_E4_E6 (τ : ℍ) : ModularUnlikelyIntersections.jScaled τ = 1728 * E₄ τ ^ 3 / (E₄ τ ^ 3 - E₆ τ ^ 2) := by
  simp only [ModularUnlikelyIntersections.jScaled]
  rw [discriminant_eq_E₄_cube_sub_E₆_sq, div_div_eq_mul_div]
  ring

theorem jComplex_differentiableOn : DifferentiableOn ℂ ModularFiniteness.jComplex {w : ℂ | 0 < w.im} := by
  have a := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have b := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)
  refine (((a.pow 3).const_mul 1728).div ((a.pow 3).sub (b.pow 2)) ?_).congr ?_
  · intro w _
    exact e4_cube_sub_e6_sq_ne_zero3 (ofComplex w)
  · intro w hw
    change ModularFiniteness.jComplex w = 1728 * E₄ (ofComplex w) ^ 3 / (E₄ (ofComplex w) ^ 3 - E₆ (ofComplex w) ^ 2)
    rw [ModularFiniteness.jComplex, dif_pos (show 0 < w.im from hw), jScaled_eq_E4_E6, ofComplex_apply_of_im_pos hw]

theorem jScaled_not_const (c : ℂ) : ∃ τ : ℍ, ModularUnlikelyIntersections.jScaled τ ≠ c := by
  by_contra h
  push Not at h
  have h1 : Tendsto (fun τ : ℍ => E₄ τ ^ 3) atImInfty (𝓝 1) := by simpa using tendsto_e4_one.pow 3
  have h2 : Tendsto (fun τ : ℍ => E₄ τ ^ 3) atImInfty (𝓝 (c * (1 ^ 3 - 1 ^ 2) / 1728)) := by
    refine ((((tendsto_e4_one.pow 3).sub (tendsto_e6_one.pow 2)).const_mul c).div_const 1728).congr
      (fun τ => ?_)
    have h3 := h τ
    rw [jScaled_eq_E4_E6] at h3
    rw [← h3]
    field_simp [e4_cube_sub_e6_sq_ne_zero3 τ]
  have h4 := tendsto_nhds_unique h1 h2
  norm_num at h4

theorem jComplex_eventually_ne (w0 : ℂ) (hw0 : 0 < w0.im) (c : ℂ) : ∀ᶠ w in 𝓝[≠] w0, ModularFiniteness.jComplex w ≠ c := by
  by_contra h
  rw [Filter.not_eventually] at h
  simp only [ne_eq, not_not] at h
  have hAnalyticEqOn := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (jComplex_differentiableOn.analyticOnNhd isOpen_upperHalfPlaneSet) analyticOnNhd_const
    (convex_halfSpace_im_gt 0).isPreconnected hw0 h
  obtain ⟨τ, hτ⟩ := jScaled_not_const c
  apply hτ
  have h5 := hAnalyticEqOn (show 0 < (τ : ℂ).im from τ.im_pos)
  simp only [ModularFiniteness.jComplex, dif_pos (show 0 < (τ : ℂ).im from τ.im_pos)] at h5
  exact h5

theorem j_arc_nonconst (z : OpenUnitInterval → ℂ) (hzAnalytic : z ∈ EntrywiseAnalyticAt) (hz : ∀ s, 0 < (z s).im) :
    (∃ s s' : OpenUnitInterval, z s ≠ z s') → ∃ s s' : OpenUnitInterval, ModularFiniteness.jComplex (z s) ≠ ModularFiniteness.jComplex (z s') := by
  rw [mem_analytic_iff2] at hzAnalytic
  obtain ⟨F, hF, hzEqF⟩ := hzAnalytic
  rintro ⟨s1, s2, hIntervalCondition⟩
  by_contra hcon
  push Not at hcon
  apply hIntervalCondition
  have hImPos7 : 0 < (F s1).im := by rw [← hzEqF s1]; exact hz s1
  have hFrequentlyEq : ∃ᶠ u in 𝓝[≠] (s1 : ℝ), F u = F s1 := by
    by_contra hParamBound2
    rw [Filter.not_frequently] at hParamBound2
    have hValueAtStart := jComplex_eventually_ne (F s1) hImPos7 (ModularFiniteness.jComplex (z s1))
    have hT : Tendsto F (𝓝[≠] (s1 : ℝ)) (𝓝[≠] (F s1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hF s1 s1.2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hParamBound2
    have h1 := hT.eventually hValueAtStart
    have h2 : ∀ᶠ u in 𝓝[≠] (s1 : ℝ), u ∈ Set.Ioo (0 : ℝ) 1 :=
      eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.mem_nhds s1.2)
    obtain ⟨u, hu1, hu2⟩ := (h1.and h2).exists
    have h3 := hcon ⟨u, hu2⟩ s1
    rw [hzEqF ⟨u, hu2⟩] at h3
    exact hu1 h3
  have hconst := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hF analyticOnNhd_const
    isPreconnected_Ioo s1.2 hFrequentlyEq
  rw [hzEqF s1, hzEqF s2]
  exact (hconst s2.2).symm

end

end ModularFiniteness.Z.RamanujanArcInputs

namespace ModularFiniteness.Z

open UpperHalfPlane hiding I
open Real Complex ModularForm RamanujanArcInputs

theorem ramanujan_identities_hold : ModularFiniteness.Z.ramanujanIdentities := ramanujan_identities

theorem arc_closure_holds : ModularFiniteness.Z.eisensteinAnalyticity := by
  intro z hzAnalytic hz
  have hRewrittenEq := hzAnalytic
  rw [mem_analytic_iff2] at hRewrittenEq
  obtain ⟨F, hF, hzEqF⟩ := hRewrittenEq
  refine ⟨?_, comp_mdiff_mem_analytic E2_mdifferentiable hzAnalytic hz, comp_mdiff_mem_analytic (ModularFormClass.holo E₄) hzAnalytic hz,
    comp_mdiff_mem_analytic (ModularFormClass.holo E₆) hzAnalytic hz, ?_, j_arc_nonconst z hzAnalytic hz⟩
  · rw [mem_analytic_iff2]
    refine ⟨fun u => 2 * π * I / 12 * F u, fun u hu => analyticAt_const.mul (hF u hu), fun t => ?_⟩
    simp only [hzEqF t]
    ring
  · intro s
    dsimp only
    have hP := arcDeriv_comp_eq E2_mdifferentiable hF hzEqF hz s
    have hQ := arcDeriv_comp_eq (ModularFormClass.holo E₄) hF hzEqF hz s
    have hR := arcDeriv_comp_eq (ModularFormClass.holo E₆) hF hzEqF hz s
    have ht : intervalDeriv (fun s => 2 * π * I * z s / 12) s = 2 * π * I / 12 * deriv F s := by
      rw [arcDeriv_eq_deriv (f := fun s => 2 * π * I * z s / 12) (H := fun u => 2 * π * I / 12 * F u) (fun t => by simp only [hzEqF t]; ring) s]
      exact ((hF s s.2).differentiableAt.hasDerivAt.const_mul _).deriv
    obtain ⟨r1, r2, hREval⟩ := ramanujan_identities_hold ⟨z s, hz s⟩
    rw [hP, hQ, hR, ht, r1, r2, hREval]
    refine ⟨by ring, by ring, by ring, fun h => e4_cube_sub_e6_sq_ne_zero3 ⟨z s, hz s⟩ (sub_eq_zero.mpr h), ?_⟩
    simp only [ModularFiniteness.jInvariantFromQR, ModularFiniteness.jComplex, dif_pos (hz s), jScaled_eq_E4_E6]

end ModularFiniteness.Z
