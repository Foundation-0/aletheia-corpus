/- Reading edition
Shows that paired rescaling preserves nonzero dyadic moduli within a factor of two and
establishes a refinement principle transferring dominance to reduced weights.
-/

module

public import P.Zeta.P.PairedWeightTransferStage
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.S.SharedIntervalScaleEnvironment
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.D.DyadicStageTransfer
public import P.Zeta.E.ExcessWeightStageTransfer
public import P.Zeta.C.CappedWeightsUnderModulusChange
public import P.Zeta.T.TransferredIndicatorWeightBounds
public import P.Zeta.S.SharedIntervalParameterMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

section Aux

variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

theorem Refinement.rescaled_dyadic_modulus_bounds {e : PairDecomposition Pl Rest σ} {q : σ → ℕ} (hq : ∀ α, ∃ j : ℕ, q α = 2 ^ j) (α : σ)
    (hNonzero : e.scaledModuli 2 q α ≠ 0) :
    (∃ j : ℕ, e.scaledModuli 2 q α = 2 ^ j) ∧ e.scaledModuli 2 q α ≤ 2 * q α ∧ q α ≤ 2 * e.scaledModuli 2 q α := by
  obtain ⟨j, hj⟩ := hq α
  unfold PairDecomposition.scaledModuli at hNonzero ⊢
  rcases hs : e.symm α with ⟨π, i⟩ | x
  · simp only [hs] at hNonzero ⊢
    split_ifs at hNonzero ⊢ with hi
    · exact ⟨⟨j + 1, by rw [hj, pow_succ, mul_comm]⟩, le_rfl, by omega⟩
    · rcases j with _ | j
      · simp [hj] at hNonzero
      · refine ⟨⟨j, by rw [hj, pow_succ, Nat.mul_div_cancel _ two_pos]⟩, by omega, ?_⟩
        rw [hj, pow_succ, Nat.mul_div_cancel _ two_pos]
        exact le_of_eq (mul_comm _ _)
  · simp only [hs] at hNonzero ⊢
    exact ⟨⟨j, hj⟩, by omega, by omega⟩

end Aux

def DyadicRefinementTransfer (hS : ZeroEstimates.BandApproximantExists) : Prop :=
  ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : PairDecomposition Pl Rest σ} {f : σ → ℤ → ℕ} {A θ : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (e.scaledModuli 2 q α)] {D R o ε S S₁ deltaR : ℝ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q 2 ν Hn J ϖ lam t),
    ScaleBounds7 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → 2 * h / lam ≤ θ → θ ≤ 1 / 8 →
    0 ≤ zc → (∀ α, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) →
    (∀ α, Real.log (e.scaledModuli 2 q α) ≤ z) →
    1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    TransferCertificate.ApproxRegime S S₁ deltaR → deltaR ≤ (sc.T)⁻¹ → R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + stageTransferBound sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, Real.log (q α) + Real.log Hn + 70 * Real.log sc.T ≤ U) → lo + (c + 60) * Real.log sc.T + Real.log Hn ≤ U → zc ≤ lo →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 → Real.log S₁ ≤ Θ →
    1 ≤ Fintype.card σ → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.scaledModuli 2 q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    ∀ s : HasLocalProductExpansion w sc h η (scaledIndicatorWeights A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ) (q'' : σ → ℕ) (_ : ∀ α, NeZero (q'' α)), AdmissibleWeight 2 ν Hn wi ∧
        ∃ s' : HasLocalProductExpansion w sc h η (scaledIndicatorWeights (A - 2 * θ) f) (e.scaledModuli 2 q)
            (D + stageTransferBound sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S)
            (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 100 * deltaR + 30 / t)
            (ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc),
          s'.y = changeModulus (A - 2 * θ) q'' (cutOutInWeight θ (e.transformedShearFamily hH.inj wi t R' hH.admissibleScale_weightTarget s.y)) ∧
          ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaledIndicatorWeights A f)) s.y lo U δ →
            PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaledIndicatorWeights (A - 2 * θ) f)) s'.y lo
              (U - Real.log Hn - 50 * Real.log sc.T) (δ + 100 * o + 5 * o₁ sc + 100 / t + Θ * Real.sqrt η)

theorem dyadic_refinement_transfer_of_band_approximant (hS : ZeroEstimates.BandApproximantExists) : DyadicRefinementTransfer hS := by
  obtain ⟨cS, hSt⟩ := move_dyadic_transfer hS
  obtain ⟨auxiliaryOffset, hAuxiliaryOffset⟩ := move_excess_weights
  obtain ⟨thirdStepOffset, hThirdStep⟩ := change_modulus_capped_weights
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = cS + auxiliaryOffset + thirdStepOffset + 30 := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl Rest _ _ _ _ e f A θ q _ _ D R o ε S S₁ deltaR k ν Hn J ϖ lam t hH
    hE hHeightAux14 hSup hθ hThetaAux4 hScale36 hfl hqz hScaleArg hz hZBound11 hmLeTheta hEAux9 hErrorAux3 hApproxAux hApproxRegime hδr hRLeS hCardZLeSOne hD hDTransferBound hErrorNonneg18 ho hε0 hEpsLeOne
    hLogQUp hlo hIndexLower3 hUT hG hLeTheta hσ hKThetaPowVarpiLeOne hWidthBounds hOrderAux2 hGapLowerBound s
  have hCSLeC : cS ≤ c := by omega
  have hT := hE.prime_power_scale_of_bounds.1
  have hTenLeT : (10 : ℝ) ≤ sc.T := (le_self_pow₀ (by norm_num) (by norm_num)).trans hT
  clear hT
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hL2 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hCMulLogTNonneg : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) hLogTNonneg
  have hOneLeTheta : 1 ≤ Θ := hz.trans hEAux9
  have hCSLogTLeCLogT : (cS : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hCSLeC) hLogTNonneg
  have hOneLeHn : (1 : ℝ) ≤ Hn := by
    have hk : 0 < k := by have := hH.kLowerBound; omega
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, hk⟩
    have hOneLeNode : (1 : ℝ) ≤ (ν ⟨0, hk⟩ : ℝ) := by exact_mod_cast h1
    linarith
  have hLogHnNonneg : 0 ≤ Real.log Hn := Real.log_nonneg hOneLeHn
  have hS1 : (1 : ℝ) ≤ S := by linarith [hApproxRegime.hHundredLe7]
  have hOneLeSOne : (1 : ℝ) ≤ S₁ := by linarith [hApproxRegime.hBase3]
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg hS1
  have hLogSOneNonneg : 0 ≤ Real.log S₁ := Real.log_nonneg hOneLeSOne
  have hSOnePowLogSNonneg : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hLogSNonneg
  have hsq : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ := mul_nonneg (Real.sqrt_nonneg _) hLogSOneNonneg
  have hRadiusParamNonneg : 0 ≤ deltaR := (one_div_pos.mpr (by linarith)).le.trans hApproxRegime.lo_le2
  have hTenDivLe : 10 / (t : ℝ) ≤ 30 / t := div_le_div_of_nonneg_right (by norm_num) (NNReal.coe_nonneg t)
  have hHNonneg : 0 ≤ h := le_trans (NNReal.coe_nonneg t) hH.heightBound7
  have hLamNonneg : 0 ≤ lam := by linarith [hH.hScaleBound32]
  have hlc : stageTransferBound sc h η m k₀ k₁ e f A 2 k cS Θ lam ε ϖ t ≤ stageTransferBound sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t :=
    stage_transfer_bound_mono_exponent hCSLeC hOneLeTheta hLamNonneg hε0 hH.hVarpiNonneg hHNonneg
  have hThetaPowCSLePowC : Θ ^ cS ≤ Θ ^ c := pow_le_pow_right₀ hOneLeTheta hCSLeC
  have hCFLog : (auxiliaryOffset : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show auxiliaryOffset ≤ c by omega)) hLogTNonneg
  have hCAuxLog : (thirdStepOffset : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show thirdStepOffset ≤ c by omega)) hLogTNonneg
  have hThetaPowMulSumBound : Θ ^ cS * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) ≤
      Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
    mul_le_mul_of_nonneg_right hThetaPowCSLePowC
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hH.etaPos.le _)) (Real.sqrt_nonneg _))
  have hab := three_hundred_mul_delta_le_o_one hE.prime_power_scale_of_bounds hδr
  have hQRealPos : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hAuxWidthPos : ∀ α, (0 : ℝ) < e.scaledModuli 2 q α := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (e.scaledModuli 2 q α))
  have hqa : ∀ α, Real.log (e.scaledModuli 2 q α) ≤ Real.log (q α) + Real.log 2 ∧
      Real.log (q α) ≤ Real.log (e.scaledModuli 2 q α) + Real.log 2 := by
    intro α
    obtain ⟨-, h1, h2⟩ := Refinement.rescaled_dyadic_modulus_bounds hH.q_pow_two α (NeZero.ne (e.scaledModuli 2 q α))
    have hDistConeLe : ((e.scaledModuli 2 q α : ℕ) : ℝ) ≤ 2 * q α := by exact_mod_cast h1
    have h2' : ((q α : ℕ) : ℝ) ≤ 2 * e.scaledModuli 2 q α := by exact_mod_cast h2
    have a1 := Real.log_le_log (hAuxWidthPos α) hDistConeLe
    have a2 := Real.log_le_log (hQRealPos α) h2'
    rw [Real.log_mul (by norm_num) (hQRealPos α).ne'] at a1
    rw [Real.log_mul (by norm_num) (hAuxWidthPos α).ne'] at a2
    constructor <;> linarith
  have hExistsAuxWidthDivisor : ∀ n : ℕ, n + 20 ≤ c → ∀ α, ∃ d : ℕ, d ∣ e.scaledModuli 2 q α ∧ NeZero d ∧
      (d : ℝ) * sc.T ^ n ≤ e.scaledModuli 2 q α ∧ (e.scaledModuli 2 q α : ℝ) ≤ 2 * sc.T ^ n * d ∧ zc ≤ Real.log d := by
    intro n hn α
    have hnc : ((n : ℝ) + 20) * Real.log sc.T ≤ c * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hLogTNonneg
    have h5 : 0 ≤ ((m : ℝ) + 1) * Real.log 5 := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    have hY : (1 : ℝ) ≤ sc.T ^ n := one_le_pow₀ hOneLeT
    have hTPowLeAuxWidth : sc.T ^ n ≤ (e.scaledModuli 2 q α : ℝ) := by
      rw [← Real.log_le_log_iff (pow_pos hTPos n) (hAuxWidthPos α), Real.log_pow]
      linarith [(hWidthBounds α).2]
    obtain ⟨p2, -, -⟩ := Refinement.rescaled_dyadic_modulus_bounds hH.q_pow_two α (NeZero.ne (e.scaledModuli 2 q α))
    obtain ⟨d, hd, ⟨i, hi⟩, h1, h2⟩ := exists_dyadic_divisor_near_ratio p2 hY hTPowLeAuxWidth
    have hDRealPos : (0 : ℝ) < d := by rw [hi]; positivity
    refine ⟨d, hd, ⟨by rw [hi]; positivity⟩, by rw [mul_comm]; exact h1, h2, ?_⟩
    have a := Real.log_le_log (hAuxWidthPos α) h2
    rw [Real.log_mul (mul_pos two_pos (pow_pos hTPos n)).ne' hDRealPos.ne',
      Real.log_mul two_ne_zero (pow_pos hTPos n).ne', Real.log_pow] at a
    linarith [(hqa α).2, hfl α]
  choose qMid hQMidDvd hQMidNeZero hQMidScaledLe hModulusLeScaledQMid hZcLeLogQMid using hExistsAuxWidthDivisor auxiliaryOffset (by omega)
  choose qReduced hQReducedDvd hqNe hQReducedScaledLe hModulusLeScaledQReduced hZcLeLogQReduced using hExistsAuxWidthDivisor 4 (by omega)
  have hAdmissible6 : ScaleBounds7 cS Θ sc h η (Fintype.card σ) := ScaleBounds7.mono hCSLeC hE
  have hTPowCSLe : sc.T ^ cS ≤ (t : ℝ) := (pow_le_pow_right₀ hOneLeT hCSLeC).trans hHeightAux14
  have hLogQLower2 : ∀ α, zc + (cS : ℝ) * Real.log sc.T + Real.log 2 ≤ Real.log (q α) := fun α => by
    linarith [hfl α]
  have hRHalf : R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 := by linarith
  have hDTotal : D + stageTransferBound sc h η m k₀ k₁ e f A 2 k cS Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤
      S / 10 ^ 10 := by linarith
  have hLoLeU : lo + 60 * Real.log sc.T + Real.log Hn ≤ U := by linarith
  have hLogQLeU : ∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U := fun α => by linarith [hLogQUp α]
  have hRLeGFive : R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 := by linarith
  have hKThetaSmall : (k : ℝ) * Θ ^ cS * ϖ ≤ 1 := by
    have : (k : ℝ) * Θ ^ cS * ϖ ≤ (k : ℝ) * Θ ^ c * ϖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hThetaPowCSLePowC (by positivity)) hH.hVarpiNonneg
    linarith
  have hLogQRange : ∀ α, ((m : ℝ) + 1) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (e.scaledModuli 2 q α) :=
    fun α => ⟨by linarith [(hWidthBounds α).1], by linarith [(hWidthBounds α).2]⟩
  have hGapBound2 : ∀ α, 20 * Θ + cS * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [hGapLowerBound α]
  obtain ⟨wi, R', hAdmissibleWi, -, -, s₁, hy1, hA1⟩ := hSt hH hAdmissible6 hTPowCSLe hSup hLogQLower2 hScaleArg hqz hz hZBound11 hmLeTheta hEAux9 hErrorAux3
    hApproxAux hApproxRegime hδr hRHalf hCardZLeSOne hD hDTotal hErrorNonneg18 ho hε0 hEpsLeOne hLogQLeU hLoLeU hUT hRLeGFive hLeTheta hσ hKThetaSmall hLogQRange hOrderAux2 hGapBound2 s
  have hUle : U - Real.log Hn - 20 * Real.log sc.T + 30 * Real.log sc.T ≤ U + 30 * Real.log sc.T := by
    linarith
  obtain ⟨s₂, hy2, hA2⟩ := hAuxiliaryOffset (U := U - Real.log Hn - 20 * Real.log sc.T) (P := transferredIndicatorWeights e h η lam A f)
    θ qMid hE.prime_power_scale_of_bounds (ScaleBounds7.mono (by omega) hE).power_bound (HasUniformWeightApproximations.mono hUle hSup) (transferred_weights_within_bounds hH)
    (fun α => by linarith [(hqa α).2, hfl α]) hScaleArg hz hZBound11 hApproxRegime (by linarith) hCardZLeSOne (by linarith)
    (fun α => by linarith [(hqa α).1, hLogQUp α]) (by linarith) hIndexLower3 (by linarith)
    (by have hThetaLeEighth2 : (θ : ℝ) ≤ 1 / 8 := by exact_mod_cast hThetaAux4
        exact_mod_cast (show (θ : ℝ) ≤ 1      by linarith))
    (fun α => ⟨hQMidDvd α, hQMidScaledLe α, hZcLeLogQMid α⟩) hσ hScale36 s₁
  have hHalfLeA2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.hHalfLeA
  have hThetaLeEighth : (θ : ℝ) ≤ 1 / 8 := by exact_mod_cast hThetaAux4
  have hTwoThetaLeA : 2 * θ ≤ A := by
    have hTwoThetaLeA2 : ((2 * θ : ℝ≥0) : ℝ) ≤ (A : ℝ) := by push_cast; linarith
    exact_mod_cast hTwoThetaLeA2
  have hInvTLeQuarter : (sc.T)⁻¹ ≤ 1 / 4 := by
    calc (sc.T)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 1 / 4 := by norm_num
  have hInvTLe4 : (sc.T)⁻¹ ≤ ((A - 2 * θ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sub hTwoThetaLeA]; push_cast; linarith
  have hGapLeOne : A - 2 * θ ≤ 1 := tsub_le_self.trans hH.a_le_one
  have hScaledTPowMono : ∀ α, (2 * sc.T ^ 4 * qReduced α : ℝ) ≤ 2 * sc.T ^ 10 * qReduced α := fun α =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by norm_num))
      (by norm_num)) (Nat.cast_nonneg _)
  obtain ⟨s₃, hSThree, hSThreeAux⟩ := hThirdStep (U := U - Real.log Hn - 20 * Real.log sc.T - 10 * Real.log sc.T)
    (P := excessWeights θ (transferredIndicatorWeights e h η lam A f)) (A - 2 * θ) qReduced
    hE.prime_power_scale_of_bounds (ScaleBounds7.mono (by omega) hE).power_bound (HasUniformWeightApproximations.mono (by linarith) hSup)
    (fun α => excess_weights_within_bounds θ (transferred_weights_within_bounds hH) α)
    (fun α => by linarith [(hqa α).2, hfl α]) hScaleArg hz hZBound11 hApproxRegime (by linarith) hCardZLeSOne (by linarith)
    (fun α => by linarith [(hqa α).1, hLogQUp α]) (by linarith) hIndexLower3 (by linarith)
    hInvTLe4 hGapLeOne hQReducedDvd (fun α => ⟨hQReducedScaledLe α, (hModulusLeScaledQReduced α).trans (hScaledTPowMono α)⟩) hZcLeLogQReduced hσ (by linarith) s₂
  have hWeightsEq := capped_excess_transferred_eq_scaled hH hθ hTwoThetaLeA
  obtain ⟨s₄, hSFour⟩ := HasLocalProductExpansion.congr_weights_preserving_y hWeightsEq s₃
  obtain ⟨s₅, hSFive⟩ := HasLocalProductExpansion.mono
    (D' := D + stageTransferBound sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S)
    (R' := R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o' := o + 100 * deltaR + 30 / t)
    (ε' := ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc)
    (by linarith) (by linarith) (by linarith) (by linarith) s₄
  refine ⟨wi, R', qReduced, hqNe, hAdmissibleWi, s₅, ?_, ?_⟩
  · rw [hSFive, hSFour, hSThree, hy2, hy1]
  · intro δ hδ
    have a3 := hSThreeAux _ (hA2 _ (hA1 δ hδ))
    rw [hSFive, hSFour]
    generalize s₃.y = Y at a3 ⊢
    rw [hWeightsEq] at a3
    exact dominance_mono_upper_error (by linarith) (by linarith) a3

end ZetaTheory.WeightedStepFiberCompatibility
