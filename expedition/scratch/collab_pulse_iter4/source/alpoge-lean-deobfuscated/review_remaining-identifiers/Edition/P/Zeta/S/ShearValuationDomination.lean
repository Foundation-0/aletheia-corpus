/- Reading edition
Transfers valuation domination from scaled indicator weights to transferred indicator
weights for a transformed shear family, quantifying the interval loss and additional
error.
-/

module

public import P.Zeta.P.PairedWeightTransferStage
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.S.SharedIntervalScaleEnvironment
public import P.Zeta.T.TransferredIndicatorWeightBounds
public import P.Zeta.A.AdmissibleModulusSelection
public import P.Zeta.S.ShearCopyComparison
public import P.Zeta.S.StageJointInputExistence
public import P.Zeta.G.GluedShearTransferAssembly
public import P.Zeta.S.ScaledBoxActionBoundAssembly
public import P.Zeta.B.BalancedStackFilteredShift
public import P.Zeta.U.UniformBoundAndEnvironmentMonotonicity
public import P.Zeta.N.NormalizedWeightTestError
public import P.Zeta.E.EmptyIndexComparison
public import P.Zeta.N.NestedModulusComparison
public import P.Zeta.A.ActionBalanceAndSaturation
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem dominates_valuation_transformed_shear : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : PairDecomposition Pl Rest σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.scaledModuli a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R' : ℕ} {o' δ : ℝ}
    (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    ScaleBounds7 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → AdmissibleWeight a ν Hn wi → (∀ α, Real.log (q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    ∀ y : StructuralData w (Box q), (∀ v, HasUniformBoundedApproximation (e.transformedFamily2 (ν v) y) (R' / t) o') →
      PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaledIndicatorWeights A f)) y lo U δ →
        PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f)) (e.transformedShearFamily hH.inj wi t R' hH.admissibleScale_weightTarget y) lo
          (U - Real.log Hn - 20 * Real.log sc.T) (δ + 100 * o' + 2 * o₁ sc + 100 / t + Θ * Real.sqrt η) := by
  obtain ⟨c₁, hC1⟩ := StageJointInput.exists_stage_joint_input_bound
  obtain ⟨c₂, hC2Bound⟩ := GluedShearTransfer.exists_glued_transfer_bound
  refine ⟨2 * (c₁ + c₂) + 10, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl Rest _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R' o' δ hH hE htc hParams hS
    hCoeffBound15 hqz hParameterAux2 hlo hUT hLogQGap y hCover18 hab
  classical
  haveI : Fintype Rest := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  intro Q' _ hQ' hQSpec J'
  rcases isEmpty_or_nonempty σ with hEmpty | hSigmaNe
  · have h0 := EmptyIndexComparison.le_zero_of_is_empty2 (w := w) (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData)
      (e.transformedShearFamily hH.inj wi t R' hH.admissibleScale_weightTarget y)
    rw [Fintype.card_eq_zero, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    exact h0
  have hT : PrimePowerApproximation.isAdmissible2 sc := hE.prime_power_scale_of_bounds
  have hTwoLeT : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hCardLe : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hE.hMLePow
  have hThreeLeLo : (3 : ℝ) ≤ sc.lo := by
    have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT).trans hE.threshold_le_half
    have hThreeLeHT : (3 : ℝ) ≤ h * sc.T := by nlinarith [sc.hundred_le_T]
    exact hThreeLeHT.trans ((le_self_pow₀ (by linarith) (by omega)).trans hE.lamLower)
  obtain ⟨heBoundOne, hWithinAux, -, -, -, -⟩ := EnvironmentLowering.environment_downgrade_bounds (c' := c₁) (by omega) hE htc hH.heightBound7
  obtain ⟨-, -, heFirst, he₂, hLargeLowerBound, hSeparation⟩ := EnvironmentLowering.environment_downgrade_bounds (c' := c₂) (by omega) hE htc hH.heightBound7
  have hTPos : 0 < t := hH.t_pos
  have hKPos : 0 < k := by have := hH.kLowerBound; omega
  have hOneLeHn : 1 ≤ Hn := by
    have h1 := hH.nodes ⟨0, hKPos⟩
    exact le_trans (by exact_mod_cast h1.1) h1.2
  obtain ⟨Q₀, hQZeroNeZero, hQZeroBound, hSizeParams, hQZeroSpec2, hQZeroScale, hQZeroAux, hLogWidthBounds, hLamGapNonneg⟩ :=
    ModulusSelection.exists_admissible_moduli hH.admissibleScale_weightTarget hH.aPrime_le_add hOneLeHn hTwoLeT hLogQGap Q' hQ' hQSpec
  have hLogQZeroLe : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [(hQZeroScale α).2]
  have hLogWidthLe : ∀ α, Real.log (e.scaledModuli a Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [(hLogWidthBounds α).2]
  have J₀ : ∀ α, w.VanishingWeights sc (Q₀ α) (boundedStepFamily h η (scaledIndicatorWeights A f) α) := fun α =>
    Classical.choice ((hS _ (hH.ok α)).1 (Q₀ α) (hQZeroScale α).1 (by linarith [(hQZeroScale α).2]))
  have J₀' : ∀ α, w.VanishingWeights sc (e.scaledModuli a Q₀ α) (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) α) := fun α =>
    Classical.choice ((hS _ (transferred_weights_within_bounds hH α)).1 (e.scaledModuli a Q₀ α) (hLogWidthBounds α).1 (by linarith [(hLogWidthBounds α).2]))
  have hQZeroGood : ∀ π, w.VanishingWeights sc (Q₀ (e.lo π)) (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) (e.lo π)) := fun π =>
    Classical.choice ((hS _ (transferred_weights_within_bounds hH (e.lo π))).1 (Q₀ (e.lo π)) (hQZeroScale (e.lo π)).1
      (by linarith [(hQZeroScale (e.lo π)).2]))
  have h0 := hab Q₀ hQZeroSpec2 hQZeroScale J₀
  have hNuMulLe : ∀ v π, ν v * (q (e.lo π) : ℤ) ≤ q (e.up π) := by
    intro v π
    have h1 := (hH.nodes v).2
    have h2 := hH.pairRatioLowerBound π
    have h3 := hH.lowerBound7
    have hQLoNonneg : (0 : ℝ) ≤ q (e.lo π) := by positivity
    have h5 : (ν v : ℝ) * q (e.lo π) ≤ Hn * q (e.lo π) := mul_le_mul_of_nonneg_right h1 hQLoNonneg
    have h6 : 0 ≤ Hn * q (e.lo π) * (J - 1) :=
      mul_nonneg (mul_nonneg (by linarith) hQLoNonneg) (by linarith)
    have h4 : (ν v : ℝ) * q (e.lo π) ≤ q (e.up π) := by linarith
    exact_mod_cast h4
  have hNuNonneg : ∀ v, 0 ≤ ν v := fun v => le_trans zero_le_one (hH.nodes v).1
  have hPointwiseEstimate2 := fun v => ShearCarryComparison.shear_copy_comparison_le hT hCardLe (hNuNonneg v) (hNuMulLe v) hQZeroSpec2 hLogQZeroLe J₀ y h0 (e := e)
  have hcp : admissiblePoint ν ((a : ℤ) * wi + 1, (a : ℤ)) :=
    ⟨Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩, fun v hvMem => hCoeffBound15.2.2 v (by
      have h5 : (a : ℤ) * wi + 1 - ν v * a = 0 := hvMem
      linear_combination h5)⟩
  set ceilBound : ℕ := ⌈(Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4)⌉₊ with hSumDef3
  have hLeCeil : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ ceilBound := Nat.le_ceil _
  have hGNonneg : 0 ≤ sc.G := by linarith [sc.hundred_le_T, sc.threshold_le_half]
  have hCardMulLe4 : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ ceilBound := by
    refine le_trans ?_ hLeCeil
    have hTNonneg : (0 : ℝ) ≤ t := t.2
    have hCardNonneg : (0 : ℝ) ≤ Fintype.card σ := by positivity
    apply mul_le_mul_of_nonneg_left _ hCardNonneg
    nlinarith
  have hControl := saturated_le_of_le hH.inj hcp hKPos hTPos (R := ceilBound) (R' := R') hPointwiseEstimate2
    (fun v => fun X hX => (BalancedStackShift.balanced_comap_stack_filtered_shift J₀ _ (e.shear_matrix_balanced (ν v)) hTPos hCardMulLe4 X hX).imp
      fun u hu => ⟨hu.1, hu.2.trans (le_max_right _ _)⟩)
    (fun v => fun X hX => (hCover18 v X hX).imp fun u hu => ⟨hu.1, hu.2.trans (le_max_left o' _)⟩)
  have hEvalInr : ∀ i, boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) (e (Sum.inr i)) =
      boundedStepFamily h η (scaledIndicatorWeights A f) (e (Sum.inr i)) := by
    intro i
    show (transferredIndicatorWeights e h η lam A f (e (Sum.inr i))).toBoundedStep h η = (scaledIndicatorWeights A f (e (Sum.inr i))).toBoundedStep h η
    congr 1
    funext j k
    simp only [transferredIndicatorWeights, PairDecomposition.transferPairedWeights, Equiv.symm_apply_apply]
  have hMainBound := hC2Bound e hSizeParams hH.aPrime_le_add hT hCardLe hH.inj hH.kLowerBound (hH.hKLe11.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))) hH.nodes wi hCoeffBound15.1 hCoeffBound15.2.1 hCoeffBound15.2.2 hH.hLogWidth
    hLamGapNonneg t hSeparation heFirst ceilBound hLeCeil hEvalInr J₀ J₀' hQZeroGood (Θ * Real.sqrt η / 2)
    (hC1 hH heBoundOne hParams hWithinAux hCoeffBound15) he₂
  have hFinal := ScaledBoxTransfer.reconstructed_expansion_action_bound hH.admissibleScale_weightTarget hSizeParams hH.aPrime_le_add hT hThreeLeLo hCardLe hCoeffBound15.1 hCoeffBound15.2.1 hOneLeHn hH.pairRatioLowerBound hH.lowerBound7 hLamGapNonneg hQZeroSpec2 hLogQZeroLe hLogWidthLe
    hH.inj hSeparation ceilBound R' J₀ J₀' hQZeroGood _ hControl hMainBound
  have hSqrtCardPos : (0 : ℝ) < Real.sqrt (Fintype.card σ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hDivCancelBound := le_mono_error2 hFinal (div_mul_cancel₀ _ hSqrtCardPos.ne').ge
  have hq4 : ∀ α, (e.scaledModuli a q α : ℝ) * sc.T ^ 4 ≤ Q' α := fun α => by
    have h6 := hQ' α
    have h7 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ hOneLeT (by norm_num)
    have hWeightNonneg : (0 : ℝ) ≤ e.scaledModuli a q α := by positivity
    nlinarith
  have hfin := PrimePowerApproximation.transfer_le hT hCardLe (e.transformedShearFamily hH.inj wi t R' hH.admissibleScale_weightTarget y) hLogWidthLe J₀' hDivCancelBound hq4 hQZeroAux J'
  have hCardPlLe : 2 * Fintype.card Pl ≤ Fintype.card σ := by
    have hCardEq := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hCardEq
    omega
  refine le_mono_error2 hfin (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hx : 0 ≤ Θ * Real.sqrt η := mul_nonneg (le_trans hLogTNonneg hE.log_square_le_of_size) (Real.sqrt_nonneg _)
  have ho' : 0 ≤ o' := by
    obtain ⟨E, -, -, hEMem, -⟩ := exists_disjoint_uniform_copy (Box q) ∅
    obtain ⟨u, -, hu⟩ := hCover18 ⟨0, hKPos⟩ E hEMem
    exact le_trans dist_nonneg hu
  exact WeightTestEstimates.weight_test_cost_bound hT (Fintype.card_pos) hCardPlLe hCardLe hLargeLowerBound ho' hx

end ZetaTheory.WeightedStepFiberCompatibility
