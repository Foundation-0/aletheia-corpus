import Mathlib
import ZilberPink.ModularCurves.LocalBranches.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Existence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.J.JInvariantExpansion

open UpperHalfPlane ModularForm Filter Topology Metric
open scoped MatrixGroups

noncomputable section

theorem differentiableOn_E4 : DifferentiableOn ℂ (fun z => E₄ (ofComplex z)) UpperHalfPlaneSet₅ :=
  UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)

theorem differentiableOn_discriminant : DifferentiableOn ℂ (fun z => discriminant (ofComplex z)) UpperHalfPlaneSet₅ :=
  UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo CuspForm.discriminant)

theorem differentiableOn_jInvariant : DifferentiableOn ℂ modularJComplex₂ UpperHalfPlaneSet₅ :=
  (differentiableOn_E4.pow 3).div differentiableOn_discriminant (fun _ _ => discriminant_ne_zero _)

theorem transf (γ : SL(2, ℤ)) (τ : ℍ) : modularJ (γ • τ) = modularJ τ ∧
    discriminant (γ • τ) =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ 12 * discriminant τ := by
  have hd : denom (γ : GL (Fin 2) ℝ) τ = (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) := by simp [denom]
  have hE : E₄ (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ (4 : ℤ) * E₄ τ :=
    SlashInvariantForm.slash_action_eqn'' E₄ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ
  have hD : discriminant (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ (12 : ℤ) * discriminant τ :=
    SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ
  have hne : denom (γ : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ _
  have hΔ : discriminant τ ≠ 0 := discriminant_ne_zero τ
  simp only [zpow_ofNat] at hE hD
  refine ⟨?_, ?_⟩
  · unfold modularJ
    rw [hE, hD]
    field_simp
  · rw [hD, hd]

theorem decay (y0 : ℝ) (hy0 : 0 < y0) : ∃ C : ℝ, ∀ τ : ℍ, y0 ≤ τ.im →
    ‖discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := by
  set F := UpperHalfPlane.cuspFunction 1 (⇑CuspForm.discriminant) with hFdef
  have hFd : DifferentiableOn ℂ F (ball 0 1) := fun q hq =>
    (ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL (mem_ball_zero_iff.mp hq)).differentiableWithinAt
  have hF0 : F 0 = 0 :=
    CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  set r := Real.exp (-2 * Real.pi * y0) with hr
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -2 * Real.pi * y0 < 0 by nlinarith [Real.pi_pos])
    rwa [Real.exp_zero] at h
  have hg : ContinuousOn (dslope F 0) (closedBall 0 r) :=
    (continuousOn_dslope (closedBall_mem_nhds (0 : ℂ) (Real.exp_pos _))).mpr
      ⟨hFd.continuousOn.mono (closedBall_subset_ball hr1),
        ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
          one_mem_strictPeriods_SL (by simp)⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hg
  refine ⟨M, fun τ hτ => ?_⟩
  set q := Function.Periodic.qParam 1 (τ : ℂ) with hqdef
  have hq : ‖q‖ = Real.exp (-2 * Real.pi * τ.im) := by
    rw [hqdef, Function.Periodic.norm_qParam]
    simp
  have hqr : q ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, hq, hr, Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  have heq : discriminant τ = F q :=
    (SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
      one_ne_zero).symm
  have hsl : F q = q * dslope F 0 q := by
    have := sub_smul_dslope F 0 q
    simp only [sub_zero, hF0, smul_eq_mul] at this
    exact this.symm
  rw [heq, hsl, norm_mul, hq, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _ hqr) (Real.exp_pos _).le

def G (q : ℂ) : ℂ :=
  UpperHalfPlane.cuspFunction 1 (⇑CuspForm.discriminant) q /
    UpperHalfPlane.cuspFunction 1 (⇑E₄) q ^ 3

theorem hInf_eq (q : ℂ) (hq : q ≠ 0) : ZilberPinkModularCurves.P.hInf q = G q := by
  simp only [ZilberPinkModularCurves.P.hInf, G, UpperHalfPlane.cuspFunction,
    Function.Periodic.cuspFunction_eq_of_nonzero _ _ hq, Function.comp_apply]
  rfl

theorem cuspFunction_E4_zero : UpperHalfPlane.cuspFunction 1 (⇑E₄) 0 = 1 := by
  rw [UpperHalfPlane.cuspFunction_apply_zero one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL)
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)]
  exact IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.tendsto_E₄.limUnder_eq

theorem analyticAt_G_zero : AnalyticAt ℂ G 0 :=
  (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL).div
    ((ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL).pow 3)
    (by rw [cuspFunction_E4_zero]; norm_num)

theorem G0 : G 0 = 0 := by
  simp only [G, cuspFunction_E4_zero, CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL, zero_div]

theorem hInf_zero : ZilberPinkModularCurves.P.hInf 0 = 0 := by
  have h1 : ZilberPinkModularCurves.P.hInf 0 = limUnder (𝓝[≠] (0 : ℂ)) ZilberPinkModularCurves.P.hInf :=
    Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne _ _
  rw [h1]
  apply Tendsto.limUnder_eq
  have hG : Tendsto G (𝓝[≠] 0) (𝓝 0) := by
    have := analyticAt_G_zero.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    rwa [G0] at this
  exact hG.congr' (eventually_nhdsWithin_of_forall fun q hq => (hInf_eq q hq).symm)

theorem hInf_eq_G : ZilberPinkModularCurves.P.hInf = G := by
  funext q
  by_cases hq : q = 0
  · rw [hq, hInf_zero, G0]
  · exact hInf_eq q hq

theorem analyticAt_hInf_zero : AnalyticAt ℂ ZilberPinkModularCurves.P.hInf 0 := by
  rw [hInf_eq_G]
  exact analyticAt_G_zero

end

end ZilberPinkModularCurves.J.JInvariantExpansion

namespace ZilberPinkModularCurves.J.JInvariantExpansion

open UpperHalfPlane ModularForm Filter Topology Metric

noncomputable section

theorem exists_half_le_norm_E4 : ∃ A : ℝ, ∀ τ : ℍ, A ≤ τ.im → (1 / 2 : ℝ) ≤ ‖E₄ τ‖ := by
  have h := IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.tendsto_E₄.eventually
    (ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp h
  refine ⟨A, fun τ hτ => ?_⟩
  have h1 : dist (E₄ τ) 1 < 1 / 2 := hA τ hτ
  rw [Complex.dist_eq, ← norm_sub_rev] at h1
  have h2 := norm_sub_norm_le (1 : ℂ) (E₄ τ)
  rw [norm_one] at h2
  linarith

theorem tail : ∃ Y0 C : ℝ, ∀ z : ℂ, Y0 ≤ z.im →
    modularJComplex₂ z * ZilberPinkModularCurves.P.hInf (ee z) = 1 ∧ 2 * Real.pi * z.im - C ≤ Real.log ‖modularJComplex₂ z‖ := by
  obtain ⟨A, hA⟩ := exists_half_le_norm_E4
  obtain ⟨C1, hC1⟩ := decay 1 one_pos
  refine ⟨max A 1, Real.log (8 * C1), fun z hz => ?_⟩
  have hz1 : 1 ≤ z.im := le_trans (le_max_right _ _) hz
  have hzpos : 0 < z.im := by linarith
  set τ : ℍ := ⟨z, hzpos⟩ with hτ
  have hτim : τ.im = z.im := rfl
  have hjC : modularJComplex₂ z = modularJ τ := by
    unfold modularJComplex₂
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hzpos]
  have hE : (1 / 2 : ℝ) ≤ ‖E₄ τ‖ := hA τ (le_trans (le_max_left _ _) hz)
  have hEne : E₄ τ ≠ 0 := fun h => by
    rw [h, norm_zero] at hE
    norm_num at hE
  have hΔ : discriminant τ ≠ 0 := discriminant_ne_zero τ
  have hq : ee z = Function.Periodic.qParam 1 (τ : ℂ) := ZilberPinkModularCurves.ee_eq_qParam_one z
  have hh : ZilberPinkModularCurves.P.hInf (ee z) = discriminant τ / E₄ τ ^ 3 := by
    rw [hq, hInf_eq _ (Function.Periodic.qParam_ne_zero _), G,
      SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
        one_ne_zero,
      SlashInvariantFormClass.eq_cuspFunction E₄ τ one_mem_strictPeriods_SL one_ne_zero]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hjC, hh]
    unfold modularJ
    field_simp
  · rw [hjC]
    have hD := hC1 τ (by rw [hτim]; exact hz1)
    rw [hτim] at hD
    have hDpos : 0 < ‖discriminant τ‖ := norm_pos_iff.mpr hΔ
    have hexp := Real.exp_pos (-2 * Real.pi * z.im)
    have hC1pos : 0 < C1 := by
      by_contra hc
      have hc' := not_lt.mp hc
      nlinarith
    have hE3 : (1 / 8 : ℝ) ≤ ‖E₄ τ‖ ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hE 3
      norm_num at this ⊢
      linarith
    have hnj : ‖modularJ τ‖ = ‖E₄ τ‖ ^ 3 / ‖discriminant τ‖ := by
      unfold modularJ
      rw [norm_div, norm_pow]
    have hepos := Real.exp_pos (2 * Real.pi * z.im)
    have hkey : Real.exp (2 * Real.pi * z.im) / (8 * C1) ≤ ‖modularJ τ‖ := by
      rw [hnj, div_le_div_iff₀ (by positivity) hDpos]
      have hm : Real.exp (2 * Real.pi * z.im) * Real.exp (-2 * Real.pi * z.im) = 1 := by
        rw [← Real.exp_add, show 2 * Real.pi * z.im + -2 * Real.pi * z.im = 0 by ring,
          Real.exp_zero]
      calc Real.exp (2 * Real.pi * z.im) * ‖discriminant τ‖
          ≤ Real.exp (2 * Real.pi * z.im) * (C1 * Real.exp (-2 * Real.pi * z.im)) :=
            mul_le_mul_of_nonneg_left hD hepos.le
        _ = C1 := by rw [mul_left_comm, hm, mul_one]
        _ ≤ ‖E₄ τ‖ ^ 3 * (8 * C1) := by nlinarith
    have hlog := Real.log_le_log (by positivity) hkey
    rw [Real.log_div hepos.ne' (by positivity), Real.log_exp] at hlog
    linarith

theorem j2 : ZilberPinkModularCurves.P.J2 := by
  intro c
  obtain ⟨τ, hτ⟩ := IsogenyEstimate.TranscendenceArgument.U1zero_holds c
  refine ⟨τ, ?_⟩
  unfold modularJ
  rw [hτ, mul_div_assoc, div_self (discriminant_ne_zero τ), mul_one]

end

end ZilberPinkModularCurves.J.JInvariantExpansion

namespace ZilberPinkModularCurves.J

theorem J1_holds : ZilberPinkModularCurves.P.J1 :=
  ⟨⟨JInvariantExpansion.differentiableOn_jInvariant, JInvariantExpansion.differentiableOn_discriminant⟩, JInvariantExpansion.transf, JInvariantExpansion.decay,
    JInvariantExpansion.analyticAt_hInf_zero, JInvariantExpansion.hInf_zero, JInvariantExpansion.tail⟩

theorem J2_holds : ZilberPinkModularCurves.P.J2 := JInvariantExpansion.j2

end ZilberPinkModularCurves.J
