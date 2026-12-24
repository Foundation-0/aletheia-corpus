/- Reading edition
Defines hypothesis bundles for truncation and scaling steps with an explicit error budget,
and proves each bundle yields its corresponding step statement for some constant.
-/

module
public import P.Zeta.W.WittValuationTransferConditions
public import P.Zeta.D.DyadicRefinementAndDominanceTransfer
public import P.Zeta.W.WeightDependentModulusTransfer
public import P.Zeta.S.StageExpansionBasics
public import P.Zeta.S.SharedIntervalParameterMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.MatrixExpBound
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility
open ZetaTheory.MatrixExpBound.StageBasics

structure TruncationStepHypotheses (c : ℕ) (Θ : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] (f : Λ → ℤ → ℕ) (θ : ℝ≥0) {k : ℕ} (ν : Fin k → ℤ) (Hn J ϖ lam : ℝ) (t : ℝ≥0)
    (lo U zc z S₀ S₁ deltaR lo2 hiLevel radiusBound3 offsetBound2 epsilonBound : ℝ) : Prop where
  ne : Nonempty Λ
  env : ScaleBounds7 c Θ sc h η (Fintype.card (Λ × Fin (m + 1)))
  hAuxCondition4 : sc.T ^ c ≤ (t : ℝ)
  hWindow2 : HasUniformWeightApproximations w sc h η m 0 (topScaleIndex η) lo (U + 30 * Real.log sc.T) zc
  joinShiftedUnit : UnitIntervalModel η f
  stage_identity : ∀ ℓ k, f ℓ k ≤ m
  ratio : Real.exp (topScaleIndex η * η) ≤ 1.9
  hTwoHDivLamLeTheta : 2 * h / lam ≤ θ
  theta_le : θ ≤ 1 / 8
  kLowerBound : 3 ≤ k
  hKLe11 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  inj : Function.Injective ν
  nodes : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn
  hLogWidth : Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ)
  t_pos : 0 < t
  logBalancedWordCount_eq_sum : lam = k * (t : ℝ)
  hScaleBound32 : 16 * h ≤ lam
  heightBound7 : (t : ℝ) ≤ h
  lowerBound7 : 4 ≤ J
  min_le : J ≤ sc.T
  hWidthSq : ϖ ^ 2 = 10 * Real.log J / J
  hVarpiNonneg : 0 ≤ ϖ
  hKThetaPowVarpiLeOne : k * Θ ^ c * ϖ ≤ 1
  m_le_n : m ≤ sc.n
  hZcNonneg : 0 ≤ zc
  hScaleCondition5 : zc ≤ lo
  floor : zc + c * Real.log sc.T + Real.log 2 ≤ lo2 * Real.log 2
  hLogSumLeLo : (m + 1) * Real.log 5 + c * Real.log sc.T ≤ lo2 * Real.log 2
  ceil : hiLevel * Real.log 2 ≤ z
  logBound2 : 1 ≤ z
  valLeOne : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ)
  mLeN : (m : ℝ) ≤ Θ
  hZLeTheta : z ≤ Θ
  hLogTwoHnLeTheta : Real.log (2 * Hn) ≤ Θ
  rat : TransferCertificate.ApproxRegime S₀ S₁ deltaR
  hDeltaRLeInvT : deltaR ≤ sc.T⁻¹
  hSizeLeHalfS : radiusBound3 ≤ S₁ / 2
  hSizeAddSixLeGPow : radiusBound3 + 6 ≤ sc.G ^ 5
  hSizeDivSqrtCardLeTheta : radiusBound3 / Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ
  hCardMulZLeS : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁
  hLogSLeTheta : Real.log S₁ ≤ Θ
  hOffsetLeInvSqrtT : offsetBound2 ≤ sc.T ^ (-(1 / 2 : ℝ))
  hErrorLeOne4 : epsilonBound ≤ 1
  lo_le : lo ≤ 3 * Θ
  u_bound : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)

def truncationErrorBudget (c : ℕ) (sc : InfiniteDepthScaling) (h η : ℝ) (M k : ℕ) (Θ lam ε ϖ : ℝ) (t : ℝ≥0) (S₀ S₁ : ℝ) : ℝ :=
  M * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
    (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) + 200 * S₁ ^ 6 * Real.log S₀

set_option maxHeartbeats 800000 in
theorem truncation_step_of_hypotheses (hH : ZeroEstimates.BandApproximantExists) (hL : DyadicRefinementTransfer hH) : ∃ c : ℕ, ∀ {Θ : ℝ} {w : Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {Λ : Type}
    [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ} {θ : ℝ≥0} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    {lo U zc z S₀ S₁ deltaR lo2 hiLevel radiusBound3 offsetBound2 epsilonBound : ℝ},
    TruncationStepHypotheses c Θ w sc h η m f θ ν Hn J ϖ lam t lo U zc z S₀ S₁ deltaR lo2 hiLevel radiusBound3 offsetBound2 epsilonBound →
    AdjacentTransferCondition w sc h η m f θ Hn J lo2 hiLevel lo U (S₀ / 10 ^ 10) radiusBound3 offsetBound2 epsilonBound
      (truncationErrorBudget c sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam epsilonBound ϖ t S₀ S₁)
      (2000 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁) (100 * deltaR + 30 / t)
      (Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) (Real.log Hn + 50 * Real.log sc.T)
      (100 * offsetBound2 + 5 * o₁ sc + 100 / t + Θ * Real.sqrt η) (Real.log Hn + (70 + c) * Real.log sc.T + 20 * Θ) := by
  obtain ⟨c, hc⟩ := hL
  refine ⟨c + 1, ?_⟩
  intro Θ w sc h η m Λ _ _ f θ k ν Hn J ϖ lam t lo U zc z S₀ S₁ deltaR lo2 hiLevel radiusBound3 offsetBound2 epsilonBound width_params_exist
  intro s e A D R o ε Uc hs hSRel hGapLe hStep70 hA1 hA2 hD hDLe12 hR ho ho' hε hε' hUc hBalance6 st
  haveI := width_params_exist.ne
  have env := width_params_exist.env
  have hη : 0 < η := env.etaPos
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) env.prime_power_scale_of_bounds.1
  have hLogTNonneg4 : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT5
  have hScaleAux24 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTwoLeTenPow : (2 : ℝ) ≤ 10 ^ 5000 :=
    le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0))
  have hLogTwoLeLogT : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (le_trans hTwoLeTenPow env.prime_power_scale_of_bounds.1)
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) width_params_exist.rat.hBase3
  have hδr : 0 ≤ deltaR := le_trans (one_div_nonneg.mpr hS₁) width_params_exist.rat.lo_le2
  have hLogSOneNonneg : 0 ≤ Real.log S₁ := Real.log_nonneg (le_trans (by norm_num) width_params_exist.rat.hBase3)
  have hΘ : 1 ≤ Θ := le_trans width_params_exist.logBound2 width_params_exist.hZLeTheta
  have ht : (0 : ℝ) < t := NNReal.coe_pos.mpr width_params_exist.t_pos
  have hh : 0 < h := lt_of_lt_of_le ht width_params_exist.heightBound7
  have hLamNonneg : 0 ≤ lam := by linarith [width_params_exist.hScaleBound32]
  have hCLogTNonneg : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg c) hLogTNonneg4
  have hThetaPowLeSucc : Θ ^ c ≤ Θ ^ (c + 1) := pow_le_pow_right₀ hΘ (Nat.le_succ c)
  have hEtaQuarterNonneg : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hη.le _
  have hY : 0 ≤ Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) :=
    add_nonneg (add_nonneg (Real.sqrt_nonneg ϖ) hEtaQuarterNonneg) (Real.sqrt_nonneg _)
  have hLogHnNonneg : 0 ≤ Real.log Hn := by
    have hFirstNode := width_params_exist.nodes ⟨0, by have := width_params_exist.kLowerBound; omega⟩
    have h1 : (1 : ℝ) ≤ (ν ⟨0, by have := width_params_exist.kLowerBound; omega⟩ : ℝ) := by exact_mod_cast hFirstNode.1
    exact Real.log_nonneg (le_trans h1 hFirstNode.2)
  have hfl := width_params_exist.floor
  have hWidthBounds := width_params_exist.hLogSumLeLo
  have hApplyCast := hBalance6
  push_cast at hfl hWidthBounds hApplyCast
  have hm : ∀ α : Λ × Fin (m + 1), lo2 ≤ (e α.2 : ℝ) ∧ (e α.2 : ℝ) + 1 ≤ hiLevel := fun α =>
    hStep70 α.2 (Nat.lt_succ_iff.mp α.2.isLt)
  have hb : ∀ α : Λ × Fin (m + 1), lo2 * Real.log 2 ≤ e α.2 * Real.log 2 ∧
      e α.2 * Real.log 2 + Real.log 2 ≤ hiLevel * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hm α).1 hScaleAux24.le, by
      have := mul_le_mul_of_nonneg_right (hm α).2 hScaleAux24.le
      linarith⟩
  have hlm : ∀ α : Λ × Fin (m + 1), lo2 - 1 ≤ (shiftExponentUp e s α.2 : ℝ) ∧ (shiftExponentUp e s α.2 : ℝ) ≤ hiLevel := by
    intro α
    have hα := hm α
    unfold shiftExponentUp
    simp only [Function.update_apply]
    split_ifs with h1 h2
    · rw [h1] at hα
      push_cast [Nat.cast_sub hSRel]
      constructor <;> linarith [hα.1, hα.2]
    · have h3 := hStep70 (s + 1) (by omega)
      push_cast
      exact ⟨by linarith only [h3.1, h3.2], by linarith only [h3.1, h3.2]⟩
    · exact ⟨by linarith only [hα.1, hα.2], by linarith only [hα.1, hα.2]⟩
  have hba : ∀ α : Λ × Fin (m + 1), (lo2 - 1) * Real.log 2 ≤ shiftExponentUp e s α.2 * Real.log 2 ∧
      shiftExponentUp e s α.2 * Real.log 2 ≤ hiLevel * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hlm α).1 hScaleAux24.le, mul_le_mul_of_nonneg_right (hlm α).2 hScaleAux24.le⟩
  obtain ⟨qa, hqa⟩ := adjacentMarking_dyadic_shift (Λ := Λ) s hs hSRel
  haveI : ∀ α, NeZero ((adjacentLevelMarking m s hs Λ).scaledModuli 2 (dyadicModulus m e) α) := fun α => by
    rw [hqa]
    infer_instance
  have hlq : ∀ α : Λ × Fin (m + 1), Real.log ((dyadicModulus m e α : ℕ) : ℝ) = e α.2 * Real.log 2 := fun α =>
    log_two_pow_cast _
  have hLogWidthEq : ∀ α : Λ × Fin (m + 1), Real.log (((adjacentLevelMarking m s hs Λ).scaledModuli 2 (dyadicModulus m e) α : ℕ) : ℝ) =
      shiftExponentUp e s α.2 * Real.log 2 := fun α => by
    rw [hqa]
    exact log_two_pow_cast _
  have hA : (A : ℝ) ≤ 1 := by exact_mod_cast hA2
  have hAuxEstimate : satisfiesStageHypotheses sc h η m 0 (topScaleIndex η) (adjacentLevelMarking m s hs Λ) (shiftedProfile3 m f) A (dyadicModulus m e) 2 ν Hn J ϖ lam t :=
    { prime_power_scale_of_bounds := env.prime_power_scale_of_bounds
      etaPos := hη
      hHalfLeA := by
        rw [← NNReal.coe_le_coe]
        have : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
        rw [this]
        linarith [NNReal.coe_nonneg θ]
      a_le_one := hA2
      stage_identity := fun α j => by
        unfold shiftedProfile3
        have := width_params_exist.stage_identity α.1 j
        omega
      mLeN := width_params_exist.m_le_n
      pairStepBounds := fun π j => level_profile_lo_le_up s hs f π j
      ok := fun α => scaledShiftedWeight_withinBounds hη hA2 width_params_exist.joinShiftedUnit width_params_exist.stage_identity α
      kZeroNonneg := le_refl 0
      ratio := width_params_exist.ratio
      admissibleScale_weightTarget := qa
      q_pow_two := fun α => ⟨e α.2, rfl⟩
      aPrime_le_add := le_refl 2
      kLowerBound := width_params_exist.kLowerBound
      hKLe11 := width_params_exist.hKLe11
      inj := width_params_exist.inj
      nodes := width_params_exist.nodes
      hLogWidth := width_params_exist.hLogWidth
      t_pos := width_params_exist.t_pos
      logBalancedWordCount_eq_sum := width_params_exist.logBalancedWordCount_eq_sum
      hScaleBound32 := width_params_exist.hScaleBound32
      heightBound7 := width_params_exist.heightBound7
      pairRatioLowerBound := fun π => by
        obtain ⟨hu, hl⟩ := adjacentLevelMarking_up_lo (Λ := Λ) s hs π
        rw [hu, hl]
        simpa [dyadicModulus] using hGapLe
      lowerBound7 := width_params_exist.lowerBound7
      min_le := width_params_exist.min_le
      hVarpiNonneg := width_params_exist.hVarpiNonneg
      hWidthSq := width_params_exist.hWidthSq }
  have hWeightNonneg : 0 ≤ shiftedWeightSum η m f s := Finset.sum_nonneg fun ℓ _ => wt_nonneg _ hη _ _ _
  have hSuccWeightNonneg : 0 ≤ shiftedWeightSum η m f (s + 1) := Finset.sum_nonneg fun ℓ _ => wt_nonneg _ hη _ _ _
  have hsum : (∑ π : Λ, ((WeightSystem.indicatorBelow (shiftedProfile3 m f ((adjacentLevelMarking m s hs Λ).up π))).wt η m 0 (topScaleIndex η) -
      (WeightSystem.indicatorBelow (shiftedProfile3 m f ((adjacentLevelMarking m s hs Λ).lo π))).wt η m 0 (topScaleIndex η))) =
      shiftedWeightSum η m f (s + 1) - shiftedWeightSum η m f s := by
    unfold shiftedWeightSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    obtain ⟨hu, hl⟩ := adjacentLevelMarking_up_lo (Λ := Λ) s hs ℓ
    rw [hu, hl]
    rfl
  have hX : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t +
        Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) ≤
      (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ (c + 1) * (lam * (epsilonBound + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t +
        Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) := by
    have hr : 0 ≤ (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) :=
      mul_nonneg (by linarith only [hLamNonneg, hh]) (Real.rpow_nonneg (by linarith only [hOneLeT5]) _)
    have hx0 : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
        (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by
      have := mul_nonneg hLamNonneg (add_nonneg (add_nonneg (add_nonneg hε (Real.sqrt_nonneg ϖ)) hEtaQuarterNonneg) (Real.sqrt_nonneg (o₁ sc)))
      have := Real.sqrt_nonneg (k * lam * h * ϖ)
      linarith
    have hLamErrorLe : lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) ≤ lam * (epsilonBound + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
      mul_le_mul_of_nonneg_left (by linarith) hLamNonneg
    have hc0 : (0 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := Nat.cast_nonneg _
    exact mul_le_mul (mul_le_mul_of_nonneg_left hThetaPowLeSucc hc0) (by linarith) hx0
      (mul_nonneg hc0 (le_trans (pow_nonneg (by linarith) _) hThetaPowLeSucc))
  have hTotalBound : D + stageTransferBound sc h η m 0 (topScaleIndex η) (adjacentLevelMarking m s hs Λ) (shiftedProfile3 m f) A 2 k c Θ lam ε ϖ t +
        200 * S₁ ^ 6 * Real.log S₀ ≤
      D + A * h * (shiftedWeightSum η m f (s + 1) - shiftedWeightSum η m f s) * Real.log 2 +
        truncationErrorBudget (c + 1) sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam epsilonBound ϖ t S₀ S₁ := by
    unfold stageTransferBound truncationErrorBudget
    rw [hsum]
    push_cast
    linarith [hX]
  have hWeightDiffLogBound : (A : ℝ) * h * (shiftedWeightSum η m f (s + 1) - shiftedWeightSum η m f s) * Real.log 2 ≤
      h * shiftedWeightSum η m f (s + 1) * Real.log 2 := by
    have hScaledDiffLeSuccWeight : (A : ℝ) * (shiftedWeightSum η m f (s + 1) - shiftedWeightSum η m f s) ≤ shiftedWeightSum η m f (s + 1) := by
      nlinarith [mul_nonneg (NNReal.coe_nonneg A) hWeightNonneg, mul_le_mul_of_nonneg_right hA hSuccWeightNonneg]
    have := mul_le_mul_of_nonneg_left hScaledDiffLeSuccWeight (mul_nonneg hh.le hScaleAux24.le)
    nlinarith [this]
  have hRBound : R ≤ radiusBound3 := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2000) (Real.sqrt_nonneg
      ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * z))) hLogSOneNonneg
    linarith
  have hRDivSqrtCardLeTheta : R / Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ :=
    le_trans (div_le_div_of_nonneg_right hRBound (Real.sqrt_nonneg _)) width_params_exist.hSizeDivSqrtCardLeTheta
  have hto : 0 ≤ 30 / (t : ℝ) := div_nonneg (by norm_num) ht.le
  have h7 : ∀ α : Λ × Fin (m + 1), zc + c * Real.log sc.T + Real.log 2 ≤ Real.log ((dyadicModulus m e α : ℕ) : ℝ) :=
    fun α => by rw [hlq α]; linarith [(hb α).1]
  have hLogELeZ : ∀ α : Λ × Fin (m + 1), Real.log ((dyadicModulus m e α : ℕ) : ℝ) ≤ z :=
    fun α => by rw [hlq α]; linarith [(hb α).2, width_params_exist.ceil]
  have hLogAuxWidthLeZ : ∀ α : Λ × Fin (m + 1), Real.log (((adjacentLevelMarking m s hs Λ).scaledModuli 2 (dyadicModulus m e) α : ℕ) : ℝ) ≤ z :=
    fun α => by rw [hLogWidthEq α]; linarith [(hba α).2, width_params_exist.ceil]
  have h21 : D + stageTransferBound sc h η m 0 (topScaleIndex η) (adjacentLevelMarking m s hs Λ) (shiftedProfile3 m f) A 2 k c Θ lam ε ϖ t +
      200 * S₁ ^ 6 * Real.log S₀ ≤ S₀ / 10 ^ 10 := by linarith [hTotalBound, hDLe12, hWeightDiffLogBound]
  have hLogSumLeUc : ∀ α : Λ × Fin (m + 1), Real.log ((dyadicModulus m e α : ℕ) : ℝ) + Real.log Hn + 70 * Real.log sc.T ≤ Uc :=
    fun α => by rw [hlq α]; linarith [(hb α).2]
  have hLoSumLeUc : lo + (c + 60) * Real.log sc.T + Real.log Hn ≤ Uc := by
    have h0 := hStep70 0 (Nat.zero_le m)
    have he0 : (0 : ℝ) ≤ e 0 := Nat.cast_nonneg _
    have := mul_nonneg (show (0 : ℝ) ≤ hiLevel by linarith [h0.2]) hScaleAux24.le
    linarith [width_params_exist.lo_le]
  have h32 : (k : ℝ) * Θ ^ c * ϖ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hThetaPowLeSucc (Nat.cast_nonneg k))
      width_params_exist.hVarpiNonneg) width_params_exist.hKThetaPowVarpiLeOne
  have hLogEBounds : ∀ α : Λ × Fin (m + 1), ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log ((dyadicModulus m e α : ℕ) : ℝ) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤
        Real.log (((adjacentLevelMarking m s hs Λ).scaledModuli 2 (dyadicModulus m e) α : ℕ) : ℝ) :=
    fun α => ⟨by rw [hlq α]; linarith [(hb α).1], by rw [hLogWidthEq α]; linarith [(hba α).1]⟩
  have hThetaSumLeRemainder : ∀ α : Λ × Fin (m + 1), 20 * Θ + c * Real.log sc.T ≤ Uc - Real.log ((dyadicModulus m e α : ℕ) : ℝ) - Real.log Hn :=
    fun α => by rw [hlq α]; linarith [(hb α).2]
  have hsup : HasUniformWeightApproximations w sc h η m 0 (topScaleIndex η) lo (Uc + 30 * Real.log sc.T) zc := HasUniformWeightApproximations.mono (by linarith) width_params_exist.hWindow2
  have htc : sc.T ^ c ≤ (t : ℝ) := le_trans (pow_le_pow_right₀ hOneLeT5 (Nat.le_succ c)) width_params_exist.hAuxCondition4
  have hEnvAtC : ScaleBounds7 c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) := ScaleBounds7.mono (Nat.le_succ c) env
  obtain ⟨wi, R', q'', _, -, s', -, hResult7⟩ := hc hAuxEstimate hEnvAtC htc hsup width_params_exist.hTwoHDivLamLeTheta width_params_exist.theta_le width_params_exist.hZcNonneg h7 hLogELeZ hLogAuxWidthLeZ
    width_params_exist.logBound2 width_params_exist.valLeOne width_params_exist.mLeN width_params_exist.hZLeTheta hRDivSqrtCardLeTheta width_params_exist.hLogTwoHnLeTheta width_params_exist.rat width_params_exist.hDeltaRLeInvT
    (by linarith [width_params_exist.hSizeLeHalfS]) width_params_exist.hCardMulZLeS hD h21 ho (by linarith [width_params_exist.hOffsetLeInvSqrtT]) hε
    (le_trans hε' width_params_exist.hErrorLeOne4) hLogSumLeUc hLoSumLeUc width_params_exist.hScaleCondition5 (by linarith [width_params_exist.u_bound]) (by linarith [width_params_exist.hSizeAddSixLeGPow]) width_params_exist.hLogSLeTheta
    Fintype.card_pos h32 hLogEBounds width_params_exist.lo_le hThetaSumLeRemainder st
  obtain ⟨s₂, hs₂⟩ := HasLocalProductExpansion.mono
    (D' := D + A * h * (shiftedWeightSum η m f (s + 1) - shiftedWeightSum η m f s) * Real.log 2 +
      truncationErrorBudget (c + 1) sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam epsilonBound ϖ t S₀ S₁)
    (R' := R + 2000 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁)
    (o' := o + (100 * deltaR + 30 / t))
    (ε' := ε + (Θ ^ (c + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc)) hTotalBound le_rfl (by linarith)
    (by nlinarith [mul_le_mul_of_nonneg_right hThetaPowLeSucc hY]) s'
  obtain ⟨s₃, hs₃⟩ := congr_modulus_at hqa s₂ (boundedStepFamily h η (scaleWeights2 (A - 2 * θ) (shiftedWeightSystem m f)))
  refine ⟨s₃, fun δ hδ => hs₃ _ _ _ ?_⟩
  rw [hs₂]
  exact dominance_mono_upper_error (by linarith) (by linarith [width_params_exist.hOffsetLeInvSqrtT]) (hResult7 δ hδ)

structure ScalingStepHypotheses (c : ℕ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (lo U zc z S₀ S₁ deltaR lo2 hiLevel radiusBound3 : ℝ) : Prop where
  etaPos : 0 < η
  hLoNonneg3 : 0 ≤ lo
  hScaleCondition5 : zc ≤ lo
  prime_power_scale_of_bounds : PrimePowerApproximation.isAdmissible2 sc
  power_bound : sc.e ≤ (sc.T ^ c)⁻¹
  hWindow2 : HasUniformWeightApproximations w sc h η m 0 (topScaleIndex η) lo (U + 30 * Real.log sc.T) zc
  joinShiftedUnit : UnitIntervalModel η f
  stage_identity : ∀ ℓ k, f ℓ k ≤ m
  floor : zc ≤ lo2 * Real.log 2
  ceil : hiLevel * Real.log 2 ≤ z
  logBound2 : 1 ≤ z
  valLeOne : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ)
  rat : TransferCertificate.ApproxRegime S₀ S₁ deltaR
  hSizeLeHalfS : radiusBound3 ≤ S₁ / 2
  hCardMulZLeS : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁
  u_bound : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)

theorem scaling_step_of_hypotheses : ∃ c : ℕ, ∀ {w : Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {lo U zc z S₀ S₁ deltaR lo2 hiLevel radiusBound3 offsetBound2 : ℝ},
    ScalingStepHypotheses c w sc h η m f lo U zc z S₀ S₁ deltaR lo2 hiLevel radiusBound3 →
    ZeroExponentResetCondition w sc h η m f lo2 hiLevel lo U (S₀ / 10 ^ 10) radiusBound3 offsetBound2 (S₁ ^ 6 * Real.log S₀) deltaR (2 * deltaR) (o₁ sc)
      (10 * Real.log sc.T) (o₁ sc) (lo + (c + 30) * Real.log sc.T) := by
  obtain ⟨c, hc⟩ := ZetaTheory.WeightedStepFiberCompatibility.exists_weighted_modulus_transfer
  refine ⟨c, ?_⟩
  intro w sc h η m Λ _ _ _ f lo U zc z S₀ S₁ deltaR lo2 hiLevel radiusBound3 offsetBound2 width_params_exist
  intro e₀ e A D R o ε Uc hStep70 he₀ hA hD hDLe12 hR ho ho' hUc hBalance6 st
  have hη : 0 < η := width_params_exist.etaPos
  have hScaleAux24 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) width_params_exist.prime_power_scale_of_bounds.1
  have hLogTNonneg4 : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT5
  have hLogSZeroNonneg : 0 ≤ Real.log S₀ := Real.log_nonneg (le_trans (by norm_num) width_params_exist.rat.hHundredLe7)
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) width_params_exist.rat.hBase3
  have hδr : 0 ≤ deltaR := le_trans (one_div_nonneg.mpr hS₁) width_params_exist.rat.lo_le2
  have hPowMulLogNonneg : 0 ≤ S₁ ^ 6 * Real.log S₀ := mul_nonneg (pow_nonneg hS₁ 6) hLogSZeroNonneg
  have hCLogTNonneg : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg c) hLogTNonneg4
  have hlo := width_params_exist.hLoNonneg3
  have hHiNonneg : 0 ≤ hiLevel := by
    have h0 := hStep70 0 (Nat.zero_le m)
    have : (0 : ℝ) ≤ e 0 := Nat.cast_nonneg _
    linarith [h0.2]
  have hHiLogTwoNonneg : 0 ≤ hiLevel * Real.log 2 := mul_nonneg hHiNonneg hScaleAux24.le
  have hLoLogLeUc : lo + (c + 30) * Real.log sc.T ≤ Uc := by linarith
  have hm : ∀ α : Λ × Fin (m + 1), lo2 ≤ (e α.2 : ℝ) ∧ (e α.2 : ℝ) + 1 ≤ hiLevel := fun α =>
    hStep70 α.2 (Nat.lt_succ_iff.mp α.2.isLt)
  have hu : ∀ α : Λ × Fin (m + 1), lo2 ≤ ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) ∧
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) + 1 ≤ hiLevel := by
    intro α
    rw [Function.update_apply]
    split_ifs
    · exact he₀
    · exact hm α
  have hb : ∀ α : Λ × Fin (m + 1), lo2 * Real.log 2 ≤ e α.2 * Real.log 2 ∧
      e α.2 * Real.log 2 + Real.log 2 ≤ hiLevel * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hm α).1 hScaleAux24.le, by
      have := mul_le_mul_of_nonneg_right (hm α).2 hScaleAux24.le
      linarith⟩
  have hb₂ : ∀ α : Λ × Fin (m + 1), lo2 * Real.log 2 ≤ ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ∧
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 + Real.log 2 ≤ hiLevel * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hu α).1 hScaleAux24.le, by
      have := mul_le_mul_of_nonneg_right (hu α).2 hScaleAux24.le
      linarith⟩
  have hlq : ∀ α : Λ × Fin (m + 1), Real.log ((dyadicModulus m e α : ℕ) : ℝ) = e α.2 * Real.log 2 := fun α =>
    log_two_pow_cast _
  have hLogUpdatedEEq : ∀ α : Λ × Fin (m + 1), Real.log ((dyadicModulus m (Function.update e 0 e₀) α : ℕ) : ℝ) =
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 := fun α => log_two_pow_cast _
  have hq : replaceZeroModuli (scaleWeights2 A (shiftedWeightSystem m f)) (dyadicModulus m e) (dyadicModulus m (Function.update e 0 e₀)) =
      dyadicModulus m (Function.update e 0 e₀) := by
    funext α
    unfold replaceZeroModuli
    split_ifs with hz
    · rfl
    · have h0 : (α.2 : ℕ) ≠ 0 := fun h0 => hz (isCommonZero_of_zero_shift width_params_exist.stage_identity A α h0)
      simp only [dyadicModulus, Function.update_of_ne h0]
  haveI : ∀ α, NeZero (replaceZeroModuli (scaleWeights2 A (shiftedWeightSystem m f)) (dyadicModulus m e) (dyadicModulus m (Function.update e 0 e₀)) α) :=
    fun α => by
      unfold replaceZeroModuli
      split_ifs <;> infer_instance
  obtain ⟨s', -, hResult7⟩ := hc (k₀ := 0) (k₁ := topScaleIndex η) (U := Uc) (S := S₀) (σ := Λ × Fin (m + 1))
    (P := scaleWeights2 A (shiftedWeightSystem m f)) (q := dyadicModulus m e) (dyadicModulus m (Function.update e 0 e₀)) width_params_exist.prime_power_scale_of_bounds width_params_exist.power_bound
    (HasUniformWeightApproximations.mono (by linarith) width_params_exist.hWindow2) (fun α => scaledShiftedWeight_withinBounds hη hA width_params_exist.joinShiftedUnit width_params_exist.stage_identity α)
    (fun α => by rw [hlq α]; linarith [(hb α).1, width_params_exist.floor])
    (fun α => by rw [hlq α]; linarith [(hb α).2, width_params_exist.ceil]) width_params_exist.logBound2 width_params_exist.valLeOne width_params_exist.rat
    (by linarith [width_params_exist.hSizeLeHalfS]) width_params_exist.hCardMulZLeS (by linarith)
    (fun α => by rw [hlq α]; linarith [(hb α).2]) hLoLogLeUc width_params_exist.hScaleCondition5 (by linarith [width_params_exist.u_bound])
    (fun α => ⟨by rw [hLogUpdatedEEq α]; linarith [(hb₂ α).1, width_params_exist.floor], by rw [hLogUpdatedEEq α]; linarith [(hb₂ α).2, width_params_exist.ceil]⟩)
    (fun α => by rw [hLogUpdatedEEq α]; linarith [(hb₂ α).2]) Fintype.card_pos st
  obtain ⟨st', hst'⟩ := congr_modulus_at hq s' (boundedStepFamily h η (scaleWeights2 A (shiftedWeightSystem m f)))
  exact ⟨st', fun δ hδ => hst' _ _ _ (hResult7 δ hδ)⟩

end ZetaTheory.MatrixExpBound
