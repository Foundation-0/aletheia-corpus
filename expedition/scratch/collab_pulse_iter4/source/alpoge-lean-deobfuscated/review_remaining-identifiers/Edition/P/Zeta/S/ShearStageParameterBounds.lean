/- Reading edition
Combines band approximant existence with stage hypotheses to obtain bounds for a
transformed shear family involving the stage transfer bound and logarithmic losses.
-/

module

public import P.Zeta.P.PairedWeightTransferStage
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.S.SharedIntervalScaleEnvironment
public import P.Zeta.C.ConeDistanceErrorBudget
public import P.Zeta.S.StageWeightEnergyComparison
public import P.Zeta.L.LowerConeNormBound
public import P.Zeta.P.ParameterAssemblyBound
public import P.Zeta.C.CopiedLiftConeInput
public import P.Zeta.S.SplitSlopeBoundFromDiscriminants
public import P.Zeta.Q.QuadraticGapTransfer
public import P.Zeta.S.ScaledBoxWittInputTransfer
public import P.ZeroEstimates.L.LinearFormJetHeightBounds
import P.PrimeCoordinates.B.BoundedFiltrationsDiscretizationAndIntegrals

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

set_option maxHeartbeats 800000 in
theorem transformed_shear_stage_bounds (hS : ZeroEstimates.BandApproximantExists) : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : PairDecomposition Pl Rest σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.scaledModuli a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {D R o ε S S₁ deltaR : ℝ}
    (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    ScaleBounds7 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (e.scaledModuli a q α) ∧ Real.log (q α) ≤ z ∧ Real.log (e.scaledModuli a q α) ≤ z) →
    1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ : ℝ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    TransferCertificate.ApproxRegime S S₁ deltaR → deltaR ≤ (sc.T)⁻¹ → R + 600 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + stageTransferBound sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 →
    Real.log S₁ ≤ Θ → 1 ≤ Fintype.card σ → (∀ v v', (a : ℤ) * (ν v - ν v') + 1 ≠ 0) →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.scaledModuli a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : HasLocalProductExpansion w sc h η (scaledIndicatorWeights A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ), AdmissibleWeight a ν Hn wi ∧
        (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤ R' ∧
        (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6) ∧
        HasUniformPathApproximation (e.transformedShearFamily hH.inj wi t R' hH.admissibleScale_weightTarget s.y) (R + 600 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁)
          (D + stageTransferBound sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S)
          (o + 50 * deltaR + 10 / t) := by
  classical
  obtain ⟨auxiliaryOffset, hOffsetSpec⟩ := ApproximationBounds2.exists_cone_distance_bound hS
  obtain ⟨cN, hValEq6⟩ := ApproximationBounds2.exists_lower_cone_norm_bound hS
  obtain ⟨baseConstant, hBaseConstantSpec⟩ := ApproximationBounds2.exists_split_slope_bound
  obtain ⟨cLift, hSumMul⟩ := ApproximationBounds2.exists_parameter_assembly_bound baseConstant auxiliaryOffset cN
  refine ⟨max (max auxiliaryOffset cN) (max cLift 1), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl Rest _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t D R o ε S S₁ deltaR
    hH hScaleBounds2 hHeightAux14 hSup hScaleHyp2 hLogQGap hfl hZCastSucc2 hParameterAux2 hmLeTheta hEAux9 hErrorAux3 hApproxAux hr hδr hRS hRadiusAux4 hD0 hDataEq hLeTheta hM1 hNodeAbsLe2 hErrorNonneg18 hOBound4 hε0 hkAux4
    hParamBound3 hWidthBounds hOrderAux2 hBalance6 hUnitNondegenerate s
  set c := max (max auxiliaryOffset cN) (max cLift 1) with hc
  have hOffsetLeC : auxiliaryOffset ≤ c := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCNLeC : cN ≤ c := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcU : cLift ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  letI : Fintype Rest := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  haveI : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hH.prime_power_scale_of_bounds.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have hOneLeT : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hHundredLeLogT : 100 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le hTPos]
    refine le_trans ?_ hT
    have h3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    calc Real.exp 100 = Real.exp 1 ^ 100 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 100 := pow_le_pow_left₀ (Real.exp_pos 1).le h3 100
      _ ≤ 10 ^ 100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hOneLeTheta : 1 ≤ Θ := by linarith [hScaleBounds2.log_square_le_of_size]
  have hOneLeTPowC : 1 ≤ sc.T ^ c := one_le_pow₀ hOneLeT
  have hOneLet : (1 : ℝ) ≤ t := le_trans hOneLeTPowC hHeightAux14
  have htPos : (0 : ℝ) < t := by linarith
  have hHNonneg : 0 ≤ h := by linarith [hScaleBounds2.threshold_le_half]
  have hLamEqKMulT : lam = k * (t : ℝ) := hH.logBalancedWordCount_eq_sum
  have hThreeLeK : 3 ≤ k := hH.kLowerBound
  have hKPos : 0 < k := by omega
  have hSixteenHLeKT : 16 * h ≤ k * (t : ℝ) := hLamEqKMulT ▸ hH.hScaleBound32
  have hDeltaRNonneg : 0 ≤ deltaR := le_trans (one_div_nonneg.2 (by linarith [hr.hBase3])) hr.lo_le2
  have hOneLeLogSOne : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le (by linarith [hr.hBase3])]
    linarith [Real.exp_one_lt_d9, hr.hBase3]
  have hS0 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.hHundredLe7])
  have hKNatPos : (0 : ℕ) < k := hKPos
  have hOneLeHn : 1 ≤ Hn := by
    have h1 := hH.nodes ⟨0, hKNatPos⟩
    have : (1 : ℝ) ≤ ν ⟨0, hKNatPos⟩ := by exact_mod_cast h1.1
    linarith [h1.2]
  have hOOneNonneg : 0 ≤ o₁ sc := by unfold o₁ PrimePowerApproximation.lowDigitSum; positivity
  have hoOneLeOne : o₁ sc ≤ 1 := by
    unfold o₁ PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (neg_nonpos.2 (by positivity))
  have hA1 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.hHalfLeA
  have hA2 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.a_le_one
  have hWeightDiffSumNonneg : 0 ≤ ∑ π, ((WeightSystem.indicatorBelow (f (e.up π))).wt η m k₀ k₁ - (WeightSystem.indicatorBelow (f (e.lo π))).wt η m k₀ k₁) := by
    refine Finset.sum_nonneg fun π _ => sub_nonneg.2 ?_
    unfold WeightSystem.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun coord _ => ?_
    have hd : 0 ≤ Real.exp ((coord + 1) * η) - Real.exp (coord * η) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith [hH.etaPos]))
    refine mul_le_mul_of_nonneg_right ?_ hd
    have hEndpointOrder := (hH.pairStepBounds π coord).1
    by_cases h1 : j < f (e.lo π) coord
    · have h2 : j < f (e.up π) coord := lt_of_lt_of_le h1 hEndpointOrder
      simp [WeightSystem.indicatorBelow, h1, h2]
    · simp [WeightSystem.indicatorBelow, h1]
  have hOneLeA : 1 ≤ a := hH.admissibleScale_weightTarget.1
  have hLogANonneg : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast hOneLeA)
  have hSqrtMulLogNonneg : 0 ≤ Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ := by positivity
  have hEstimateNonneg2 : 0 ≤ stageTransferBound sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t := by
    unfold stageTransferBound
    refine add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hHNonneg) hWeightDiffSumNonneg) hLogANonneg) ?_
    have hLamNonneg : 0 ≤ lam := by rw [hLamEqKMulT]; positivity
    have : 0 ≤ Real.sqrt (k * lam * h * ϖ) := Real.sqrt_nonneg _
    have hTNegPowNonneg : 0 ≤ sc.T ^ (-(1 / 300 : ℝ)) := by positivity
    have hThetaPowNonneg : 0 ≤ Θ ^ c := by positivity
    have hEtaQuarterNonneg : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hH.etaPos.le _
    have : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
      mul_nonneg hLamNonneg (by positivity)
    positivity
  have hSOnePowMulLogNonneg : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hS0
  have hRLeHalfSOne : R ≤ S₁ / 2 := by linarith
  have hDLeSmallS : D ≤ S / 10 ^ 10 := by linarith
  have hRNonneg : 0 ≤ R := by
    obtain ⟨X₁, -, -, hX₁, -⟩ := exists_disjoint_uniform_copy (Box q) ∅
    obtain ⟨y', hy', -⟩ := s.rat X₁ hX₁
    exact AuxiliaryTheory.PrimeCoordinates.IsBoundedBy.nonneg2 hy'.range (AuxiliaryTheory.PrimeCoordinates.mass_sub_eq_one _)
  have hEtaLeHundredth : η ≤ 1 / 100 := by
    refine le_trans hScaleBounds2.etaLe ?_
    have : Θ ^ (-(c : ℝ)) ≤ Θ ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeTheta (by have hOneLeCCast : (1 : ℝ) ≤ c := (by exact_mod_cast hc1); linarith)
    rw [Real.rpow_neg_one] at this
    have : Θ⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [hScaleBounds2.log_square_le_of_size])
    linarith
  obtain ⟨X₀, -, -, hXZeroBound, -⟩ := exists_disjoint_uniform_copy (Box q) ∅
  obtain ⟨D', hDPrimeSpec, hDPrimeAux, hcmp⟩ := hOffsetSpec c hOffsetLeC hH hScaleBounds2 hHeightAux14 hSup (fun α => (hWidthBounds α).1) hOrderAux2 hBalance6 hUnitNondegenerate
    (fun α => (hfl α).2.1) hEAux9 hmLeTheta hApproxAux s X₀ hXZeroBound
  obtain ⟨b, R₀, hb1, hBSpec, hRZeroSpec, hRZeroAux, hRZeroEstimate, hfin⟩ := hSumMul c hcU (D := D) hHundredLeLogT hScaleBounds2.log_square_le_of_size hScaleBounds2.powerBound2 hScaleBounds2.threshold_le_half hHeightAux14
    hH.heightBound7 hSixteenHLeKT hThreeLeK hH.hKLe11 hScaleBounds2.rpowEq hScaleBounds2.etaLe hH.lowerBound7 hH.min_le hH.hVarpiNonneg hH.hWidthSq hParamBound3 hErrorNonneg18 hOBound4 hDeltaRNonneg hδr hε0 hkAux4
    hM1 hParameterAux2 hZCastSucc2 hEAux9 hmLeTheta hRNonneg hErrorAux3 hOneLeLogSOne hLeTheta hOneLeHn hApproxAux hOOneNonneg hoOneLeOne hA1 hA2 hWeightDiffSumNonneg hOneLeA hH.aPrime_le_add
  have hR' : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * deltaR) + 4 ≤ R₀ := by
    have ho' : o ≤ 1 := le_trans hOBound4 (Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num))
    have hDeltaRLeTenth : deltaR ≤ 1 / 10 := le_trans hδr (by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT))
    have hto : (t : ℝ) * (o + 3 * deltaR) ≤ (t : ℝ) * (13 / 10) := mul_le_mul_of_nonneg_left (by linarith) htPos.le
    have key : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * deltaR) + 4 =
        (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 5) + ((t : ℝ) * (o + 3 * deltaR) + 4 - 5 * t) := by
      ring
    have hTenLeT : (10 : ℝ) ≤ sc.T :=
      le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT
    have hTenLet : (10 : ℝ) ≤ t := le_trans (le_trans hTenLeT (le_self_pow₀ hOneLeT (by omega))) hHeightAux14
    rw [key]
    linarith
  obtain ⟨seq, hz, hFinite2, hDz, hZDist, hReduction⟩ := ApproximationBounds2.copy_lift_cone_input e hKPos hH.inj hOneLet hr (fun α => (hfl α).2.1) hZCastSucc2 hRadiusAux4 hRLeHalfSOne
    hDLeSmallS s.rat hR' X₀ hXZeroBound
  obtain ⟨nWitness, hNWitness⟩ := hValEq6 c hCNLeC hH hScaleBounds2 hHeightAux14 hSup hScaleHyp2 hLogQGap hfl hZCastSucc2 hParameterAux2 hmLeTheta hEAux9 hErrorAux3 hApproxAux hr hδr hRLeHalfSOne hRadiusAux4 hDLeSmallS hLeTheta hM1
    hNodeAbsLe2 hErrorNonneg18 hOBound4 hε0 hkAux4 hWidthBounds hOrderAux2 hBalance6 hUnitNondegenerate s R₀ hRZeroSpec hRZeroAux X₀ hXZeroBound seq hz hZDist
  obtain ⟨hGOne, hGSq, hGCube, hGFourth⟩ := ApproximationBounds2.stage_energy_comparison_and_drop hH hEtaLeHundredth
  have hTwoLeK : 2 ≤ k := by omega
  have hFiveLeRZero : (5 : ℝ) ≤ R₀ := by
    have hX : 0 ≤ R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5 := by linarith [hSqrtMulLogNonneg]
    have h1 : (1 : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤
        (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) :=
      mul_le_mul_of_nonneg_right hOneLet hX
    linarith
  have hOneLeRZero : 1 ≤ R₀ := by
    have : (1 : ℝ) ≤ R₀ := by linarith
    exact_mod_cast this
  let F : Probabilistic.UniformNodeData w.A k :=
    { E := integerExpansionData (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hH.inj) seq R₀ hz hFinite2
        (Finset.univ.sup fun v => matrixHeight (chartMatrix (ν v)))
        (fun v => Finset.le_sup (f := fun v => matrixHeight (chartMatrix (ν v))) (Finset.mem_univ v))
      node := ν
      inj := hH.inj
      mappedLift_eq := fun _ => rfl
      radius8 := R₀
      one_le_radius := hOneLeRZero
      radius_eq := fun _ => rfl
      two_le := hTwoLeK }
  have hGCoordsEq : ∀ v, LocalModels.kernelVector (F.E.g v) = ((ν v : ℚ), (1 : ℚ)) := by
    intro v
    show (-(intMatrixCast ℚ (chartMatrix (ν v)) 0 1), intMatrixCast ℚ (chartMatrix (ν v)) 0 0) = _
    rw [intMatrixCast_apply, intMatrixCast_apply]
    simp [chartMatrix]
  have hTwoLeFloorTPow : 2 ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
    apply Nat.le_floor
    have h2 : ((2 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have h4 : (2 : ℝ) ^ (100 : ℝ) = 2 ^ (100 : ℕ) := by norm_cast
      rw [h4]
      exact le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 100)
        (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 100 ≤ 5000)) hT)
    have h3 : ((2 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) = 2 := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h3] at h2
    exact_mod_cast h2
  have hRadicandNonneg : 0 ≤ ApproximationBounds2.errorBudget2 auxiliaryOffset Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T := by
    unfold ApproximationBounds2.errorBudget2
    have hVarpiNonneg2 := hH.hVarpiNonneg
    have a1 : 0 ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) * h * t * ϖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hHNonneg) (NNReal.coe_nonneg t)) hVarpiNonneg2
    have a2 : 0 ≤ (Fintype.card σ : ℝ) * (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    have a3 : 0 ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ^ 2 * (t : ℝ) ^ 2 / sc.T := div_nonneg (by positivity) hTPos.le
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)) (by linarith [sq_nonneg h])
  have hTotalNonneg : 0 ≤ ((t : ℝ) * (o + 3 * deltaR) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (ApproximationBounds2.errorBudget2 auxiliaryOffset Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) := by
    have hVarpiNonneg2 := hH.hVarpiNonneg
    have hOffsetTermNonneg : 0 ≤ (t : ℝ) * (o + 3 * deltaR) := mul_nonneg htPos.le (by linarith)
    have hScaledSqrtCardNonneg : 0 ≤ (t : ℝ) * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) := by
      have := div_nonneg (by norm_num : (0 : ℝ) ≤ 20) hTPos.le
      exact mul_nonneg (mul_nonneg htPos.le (by linarith)) (Real.sqrt_nonneg _)
    have hSqrtDivFloorNonneg : 0 ≤ Real.sqrt (ApproximationBounds2.errorBudget2 auxiliaryOffset Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hdist : ∀ v, dist (F.E.z v) (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.supportFiltration.eval2 (LocalModels.kernelVector (F.E.g v))) ≤ ((t : ℝ) * (o + 3 * deltaR) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (ApproximationBounds2.errorBudget2 auxiliaryOffset Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) := by
    intro v
    rw [hGCoordsEq v]
    have h0 := dist_triangle (seq v) (t • (e.transformedFamily2 (ν v) s.y).Y X₀)
      (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.supportFiltration.eval2 ((ν v : ℚ), (1 : ℚ)))
    have h1 := hZDist v
    have h2 := hcmp v
    show dist (seq v) _ ≤ _
    linarith
  have hOneLeCeilHn : 1 ≤ ⌈Hn⌉₊ := by
    have : (1 : ℝ) ≤ (⌈Hn⌉₊ : ℝ) := le_trans hOneLeHn (Nat.le_ceil Hn)
    exact_mod_cast this
  have hNodeAbsLe : ∀ v, |F.node v| ≤ ((⌈Hn⌉₊ : ℕ) : ℤ) := by
    intro v
    have h1 := hH.nodes v
    have h2 : ((ν v : ℤ) : ℝ) ≤ ((⌈Hn⌉₊ : ℕ) : ℝ) := le_trans h1.2 (Nat.le_ceil Hn)
    show |ν v| ≤ _
    rw [abs_of_nonneg (by linarith [h1.1] : (0 : ℤ) ≤ ν v)]
    exact_mod_cast h2
  obtain ⟨wNew, hw⟩ := hBaseConstantSpec w.A w.d k F a ⌈Hn⌉₊ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ D' b (ApproximationBounds2.errorBudget2 auxiliaryOffset Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) ((t : ℝ) * (o + 3 * deltaR) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (ApproximationBounds2.errorBudget2 auxiliaryOffset Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) hOneLeA hOneLeCeilHn hNodeAbsLe
    (fun w' v => hNodeAbsLe2 w' v) hTwoLeFloorTPow hb1 (dvd_mul_of_dvd_right hBSpec 2) (fun v => by rw [hGCoordsEq v]; exact hDPrimeSpec v)
    hTotalNonneg hRadicandNonneg hdist hDPrimeAux
  have hRhoBound2 := ApproximationBounds2.gram_defect_upper_bound F (ϱ := (t : ℝ) * (Real.sqrt (IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (scaledIndicatorWeights A f))) + (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ))) nWitness
  have hSumDLe : ∑ v, w.d.D (seq v) ≤ k * t * (D + S₁ ^ 6 * Real.log S) := by
    calc ∑ v, w.d.D (seq v) ≤ ∑ _v : Fin k, (t : ℝ) * (D + S₁ ^ 6 * Real.log S) :=
          Finset.sum_le_sum fun v _ => hDz v
      _ = k * t * (D + S₁ ^ 6 * Real.log S) := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hFinBound := hfin (∑ v, w.d.D (seq v)) F.gramDefect (norm2 (F.E.supportFiltration.eval2 ((1 : ℚ), 0))) (IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (scaledIndicatorWeights A f))) (IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f)))
    (S₁ ^ 6 * Real.log S) hSumDLe hRhoBound2 (normOf_nonneg _) (by rw [← hLamEqKMulT]; exact hNWitness) hGOne hGSq hGCube (by rw [← hLamEqKMulT]; exact hGFourth)
  have hktPos : (0 : ℝ) < k * t := mul_pos (by exact_mod_cast hKPos) htPos
  have hFiberDivLe : w.d.D (F.E.eval2 (((F.point2 a wNew).1 : ℚ), ((F.point2 a wNew).2 : ℚ))) / (k * t) ≤
      D + S₁ ^ 6 * Real.log S + stageTransferBound sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t := by
    refine le_trans ((div_le_div_iff_of_pos_right hktPos).2 hw) (le_trans hFinBound (le_of_eq ?_))
    unfold stageTransferBound
    rw [hLamEqKMulT]
    ring
  have hcop : IsCoprime ((a : ℤ) * ν wNew + 1) (a : ℤ) := ⟨1, -ν wNew, by ring⟩
  have hChartDenomNeZero : ∀ v, chartMatrix (ν v) 0 0 * ((a : ℤ) * ν wNew + 1) + chartMatrix (ν v) 0 1 * (a : ℤ) ≠ 0 := by
    intro v hc
    apply hNodeAbsLe2 wNew v
    simp [chartMatrix] at hc
    linear_combination hc
  have hFiberEq : (chartData hH.inj seq R₀ hz).supportFiltration.eval2 ((((a : ℤ) * ν wNew + 1 : ℤ) : ℚ), ((a : ℤ) : ℚ)) =
      F.E.eval2 (((F.point2 a wNew).1 : ℚ), ((F.point2 a wNew).2 : ℚ)) :=
    LocalModels.Data2.supportFiltration_eval_of_adapted _ (isAdapted_of_coprime_off_rows (mappedLift := fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v))
      (pairwise_chart_det_ne_zero hH.inj) (p := ((a : ℤ) * ν wNew + 1, (a : ℤ))) hcop hChartDenomNeZero seq R₀ hz)
  have hPairCond : admissiblePoint ν ((a : ℤ) * ν wNew + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.mp hcop, fun v hc => hNodeAbsLe2 wNew v ?_⟩
    dsimp only at hc
    linear_combination hc
  have hPairBound := hReduction ((a : ℤ) * ν wNew + 1, (a : ℤ)) hPairCond
  have hPairLiftProp : HasUniformPathApproximation (averagedStructuralData hH.inj ((a : ℤ) * ν wNew + 1, (a : ℤ)) t R₀ fun v => e.transformedFamily2 (ν v) s.y)
      (R + 300 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁)
      (D + S₁ ^ 6 * Real.log S + stageTransferBound sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t) (o + 3 * deltaR + 10 / t) :=
    pathApprox_mono hPairBound (by linarith [hRZeroEstimate])
      ((congrArg (fun x => w.d.D x / ((k : ℝ) * t)) hFiberEq).trans_le hFiberDivLe) le_rfl
  have hCoordBound := ApproximationBounds2.witt_inputs_scaled_box_transfer e hH.admissibleScale_weightTarget hH.aPrime_le_add hH.inj (ν wNew) hr (fun α => (hfl α).2.2) hZCastSucc2 hRadiusAux4 hM1
    (by linarith [hRS, hr.hBase3]) (by linarith [hDataEq, hSOnePowMulLogNonneg, hr.hHundredLe7]) hPairLiftProp
  refine ⟨ν wNew, R₀, ⟨by linarith [(hH.nodes wNew).1], (hH.nodes wNew).2, fun v => hNodeAbsLe2 wNew v⟩, hRZeroSpec, hRZeroAux, ?_⟩
  exact pathApprox_mono hCoordBound (by linarith) (by linarith [hSOnePowMulLogNonneg]) (by linarith [hDeltaRNonneg])

end ZetaTheory.WeightedStepFiberCompatibility
