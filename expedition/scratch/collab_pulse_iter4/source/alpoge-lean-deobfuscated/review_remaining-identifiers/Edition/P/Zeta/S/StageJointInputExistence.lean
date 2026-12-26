/- Reading edition
Proves there is an exponent c such that stage hypotheses, an environment, size bounds and
an admissible weight yield the joint input property for each plane with tolerance Θ√η/2.
-/

module

public import P.Zeta.B.BalancedProjectionsAndPrimeTests
public import P.Zeta.P.PairedWeightTransferStage
public import P.Zeta.S.SharedIntervalScaleEnvironment
public import P.Zeta.I.InterlacedDigitProfileInterpolation
public import P.Zeta.T.TransferredIndicatorWeightBounds
public import P.Zeta.L.LogGridStepProfiles
public import P.Zeta.L.LayeredDigitSumProfileEstimates
public import P.Zeta.P.PairedStepWeightApproximation
public import P.ZeroEstimates.U.UniformProfileInterpolationTransfer
public import P.ZeroEstimates.S.ShiftedStepDecompositionAtPrimeFrame
public import P.ZeroEstimates.S.ShearInvarianceAndModelGramEstimates
public import P.ZeroEstimates.F.FrameAtPrimeNondegeneracy
public import P.ZeroEstimates.F.FibreInterpolationNormBounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.StageJointInput

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.WeightedStepFiberCompatibility.PairedProjectionTests ZetaTheory.LayeredProfileEstimates

theorem exists_stage_joint_input_bound : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {Θ : ℝ}
    {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : PairDecomposition Pl Rest σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ}
    {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ},
    satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t → ScaleBounds7 c Θ sc h η (Fintype.card σ) → (m : ℝ) ≤ Θ →
    sc.T ^ c ≤ (t : ℝ) → AdmissibleWeight a ν Hn wi →
    ∀ π, PrimeInterpolationBound w sc ν a wi t (boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π)) (boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π))
      (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) (e.up π)) (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) (e.lo π))
      (Θ * Real.sqrt η / 2) := by
  refine ⟨1, ?_⟩
  intro w sc h η m k₀ k₁ Θ σ Pl Rest _ _ _ _ e f A q a k ν Hn J ϖ lam t wi hH hScaleBound hMLeTheta hTLeT hPAux π
  classical
  have hEtaPos : 0 < η := hH.etaPos
  have hTCastPos : (0 : ℝ) < t := by exact_mod_cast hH.t_pos
  have hHPos : 0 < h := lt_of_lt_of_le hTCastPos hH.heightBound7
  have hOneLeTheta : 1 ≤ Θ := by
    have hThreeLeT : (3 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hH.prime_power_scale_of_bounds.1
    have hExpOneLtThree : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hl : 1 ≤ Real.log sc.T := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith
    linarith [hScaleBound.log_square_le_of_size]
  have hEtaLeOne : η ≤ 1 := by
    have h1 := hScaleBound.etaLe
    have h2 : Θ ^ (-((1 : ℕ) : ℝ)) ≤ 1 := by
      rw [Nat.cast_one, Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ hOneLeTheta
    linarith
  have hThreeLeK : 3 ≤ k := hH.kLowerBound
  have hA2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.hHalfLeA
  have hsa : IsDecreasingProfile sc.n (boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π)) :=
    is_decreasing_profile_mono9 (WeightSystem.toBoundedStep_isBounded (hH.ok _) h η) hH.mLeN
  have hLowerFamilySpec : IsDecreasingProfile sc.n (boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π)) :=
    is_decreasing_profile_mono9 (WeightSystem.toBoundedStep_isBounded (hH.ok _) h η) hH.mLeN
  have hX : IsDecreasingProfile sc.n (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) (e.up π)) :=
    is_decreasing_profile_mono9 (WeightSystem.toBoundedStep_isBounded (transferred_weights_within_bounds hH _) h η) hH.mLeN
  have hY : IsDecreasingProfile sc.n (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) (e.lo π)) :=
    is_decreasing_profile_mono9 (WeightSystem.toBoundedStep_isBounded (transferred_weights_within_bounds hH _) h η) hH.mLeN
  have hint : ∀ j μ, boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π) j μ ≤ boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π) j μ ∧
      boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π) (j + 1) μ ≤ boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π) j μ := by
    intro j μ
    rcases le_or_gt μ 0 with hμ | hμ
    · simp [step_weights_of_nonpos _ hμ]
    · rw [step_base_weights_of_pos _ _ hμ, step_base_weights_of_pos _ _ hμ, step_base_weights_of_pos _ _ hμ]
      obtain ⟨p1, p2⟩ := hH.pairStepBounds π (⌈Real.log (μ / h) / η⌉ - 1)
      constructor
      · apply mul_le_mul_of_nonneg_left _ bot_le
        split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
      · apply mul_le_mul_of_nonneg_left _ bot_le
        split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have hScaledEndpoints : ∀ j μ, (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π)) j μ ≤ (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π)) j μ ∧
      (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π)) (j + 1) μ ≤ (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π)) j μ := by
    intro j μ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hint j μ).1 bot_le, mul_le_mul_of_nonneg_left (hint j μ).2 bot_le⟩
  have hScaledEntryCases : ∀ j μ, (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π)) j μ = (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π)) j μ ∨
      (2 * μ / k ≤ ((t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π)) j μ : ℝ) - (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π)) j μ ∧
        ((t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π)) j μ : ℝ) - (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π)) j μ ≤ μ) := by
    intro j μ
    rcases le_or_gt μ 0 with hμ | hμ
    · left; simp [step_weights_of_nonpos _ hμ]
    simp only [Pi.smul_apply, smul_eq_mul, step_base_weights_of_pos _ _ hμ]
    obtain ⟨p1, p2⟩ := hH.pairStepBounds π (⌈Real.log (μ / h) / η⌉ - 1)
    by_cases hu : j < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) <;>
      by_cases hl : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
    · left; simp [hu, hl]
    · right
      have hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
          f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) := by omega
      obtain ⟨-, hJSpec2, hEntryRelation, -⟩ := active_transfer_layer_window hH π j hμ hD
      simp only [hu, hl, if_true, if_false, mul_one, mul_zero, NNReal.coe_mul, NNReal.coe_zero, sub_zero]
      have hA1 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.a_le_one
      have hCardNe2 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hLamEqKT : lam = k * (t : ℝ) := hH.logBalancedWordCount_eq_sum
      have hSixteenHLeLam : 16 * h ≤ lam := hH.hScaleBound32
      constructor
      · rw [div_le_iff₀ hCardNe2]
        have : (t : ℝ) * A * k = A * lam := by rw [hLamEqKT]; ring
        rw [this]
        nlinarith
      · have : (t : ℝ) * A ≤ t := by nlinarith
        linarith [hH.heightBound7]
    · exfalso; omega
    · left; simp [hu, hl]
  obtain ⟨hComparisonFirst, hComparisonSecond, hGapEstimate⟩ := decreasing_profiles_of_transfer (k := k) (isDecreasingProfile_smul3 hsa t) (isDecreasingProfile_smul3 hLowerFamilySpec t) hScaledEndpoints hScaledEntryCases
  have hfin : η / 4 * Real.sqrt (m * Real.log (2 * h / h)) + η / 4 * Real.sqrt (m * Real.log (2 * h / h)) ≤
      Θ * Real.sqrt η / 2 := by
    have hLogTwoHDivH : Real.log (2 * h / h) = Real.log 2 := by rw [mul_div_assoc, div_self hHPos.ne', mul_one]
    rw [hLogTwoHDivH]
    have hLogTwoLeOne : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hsq : Real.sqrt (m * Real.log 2) ≤ Real.sqrt Θ :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hSqrtEtaMulSelf : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hEtaPos.le
    have hSqrtThetaMulSelf : Real.sqrt Θ * Real.sqrt Θ = Θ := Real.mul_self_sqrt (by linarith)
    have hSqrtEtaLeOne : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr hEtaLeOne
    have hOneLeSqrtTheta : 1 ≤ Real.sqrt Θ := Real.one_le_sqrt.mpr hOneLeTheta
    have hSqrtEtaNonneg : 0 ≤ Real.sqrt η := Real.sqrt_nonneg η
    have key : η * Real.sqrt Θ ≤ Θ * Real.sqrt η := by
      have hle : Real.sqrt η ≤ Real.sqrt Θ := le_trans hSqrtEtaLeOne hOneLeSqrtTheta
      have e1 : η * Real.sqrt Θ = Real.sqrt η * (Real.sqrt η * Real.sqrt Θ) := by
        linear_combination (-Real.sqrt Θ) * hSqrtEtaMulSelf
      have e2 : Θ * Real.sqrt η = Real.sqrt Θ * (Real.sqrt η * Real.sqrt Θ) := by
        linear_combination (-Real.sqrt η) * hSqrtThetaMulSelf
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right hle (mul_nonneg hSqrtEtaNonneg (Real.sqrt_nonneg Θ))
    calc η / 4 * Real.sqrt (m * Real.log 2) + η / 4 * Real.sqrt (m * Real.log 2)
        = η * Real.sqrt (m * Real.log 2) / 2 := by ring
      _ ≤ η * Real.sqrt Θ / 2 := by gcongr
      _ ≤ Θ * Real.sqrt η / 2 := by linarith
  refine forMostGoodPrimes_of_seven_le _ _ (by norm_num) _ fun P h7 => ?_
  intro E₁ E₂ hU hEAux ha0 _ z hz
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI := (w.core P).dense
  have hcone : ∀ (b : ℕ → ℝ → ℝ≥0) (E : SampleDomain → ZMod ((P : ℕ) ^ sc.n)),
      w.cone2 P sc.n b E = (w.core P).shiftIncrement (layeredDigitSum (w.sys P h7) sc.n b E) := fun b E => by
    simp only [Setup2.cone2, dif_pos h7]
  have hNuModInjective : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)) := by
    intro v v' hImageEq10
    apply hEAux
    have := congrArg (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))) hImageEq10
    simpa [map_intCast] using this
  have hNcard : (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))).card = k := by
    rw [Finset.card_image_of_injective _ (fun v v' hImageEq10 => hNuModInjective (OnePoint.coe_injective hImageEq10))]
    simp
  have hAModNeZero : ((a : ℕ) : ZMod (P : ℕ)) ≠ 0 := by
    intro h0
    apply ha0
    have := congrArg (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))) h0
    simpa [map_natCast] using this
  have hScaledMapNondeg : Uniform2 (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
      (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) := by
    have haU : IsUnit ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) := by
      have hnd : ¬ (P : ℕ) ∣ a := fun hd => hAModNeZero ((ZMod.natCast_eq_zero_iff a P).2 hd)
      have hcop : Nat.Coprime a ((P : ℕ) ^ sc.n) :=
        Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd).symm
      exact ⟨ZMod.unitOfCoprime a hcop, ZMod.coe_unitOfCoprime a hcop⟩
    have hg : IsUnit (!![((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)),
        ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) * ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) + 1; 0, 1]) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      simpa [Matrix.det_fin_two_of] using haU
    have h := (DigitPartitions.nondegenerate_unit_matrix_transform hU hg).toPaired
    convert h using 1
    funext ω
    simp [ratio_scalar_descends, Fin.sum_univ_two]
    ring
  have hETwoNondeg : Uniform2 E₂ := hU.snd
  have hZOnNu : ∀ v, z (((ν v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) =
      (w.core P).shiftIncrement (Cone.pairedCone (w.sys P h7) sc.n (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π))
        (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π)) E₁ E₂ (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
    intro v
    have hF := relation_of_integer_shift (p := (P : ℕ)) E₁ E₂ (ν v)
    have hL := Cone.ConeLemmas.IsAdaptedProjectiveBasis.exists_uniform_multiplier_of_lifts hF hU
    rw [hz v, Cone.projective_eq_digit_sums_of_frame (w.sys P h7) (isDecreasingProfile_smul3 hsa t) (isDecreasingProfile_smul3 hLowerFamilySpec t)
      (fun m' μ _ => hScaledEndpoints m' μ) hU hF, hcone, hcone, Cone.layeredDigitSum_smul (w.sys P h7) hsa t hL.toPaired,
      Cone.layeredDigitSum_smul (w.sys P h7) hLowerFamilySpec t hL.snd, ← MetricCone.smul_box, Core.pushforward_smul, Core.pushforward_add]
  have hCoreEstimate := fibreInterp_eq_core_map (w.core P) ν
    (fun u => Cone.pairedCone (w.sys P h7) sc.n (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.up π))
        (t • boundedStepFamily h η (scaledIndicatorWeights A f) (e.lo π)) E₁ E₂ u) z hZOnNu
    ((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹)
  have hShiftedPointEq : ((((wi : ℤ) : algClosureZMod P) + ((a : ℕ) : algClosureZMod P)⁻¹ : algClosureZMod P) : OnePoint (algClosureZMod P)) =
      ((algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))
        ((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹) : AlgebraicClosure (ZMod (P : ℕ))) :
          OnePoint (AlgebraicClosure (ZMod (P : ℕ)))) := by
    simp [map_add, map_inv₀, map_intCast, map_natCast]
  have hcs := Cone.fibreInterp_pairedCone_add_fixed (w.sys P h7) w.uniform_zilber_pink_of_reduction (isDecreasingProfile_smul3 hsa t) (isDecreasingProfile_smul3 hLowerFamilySpec t)
    (fun i μ _ => hScaledEndpoints i μ) (by rw [hNcard]; exact hThreeLeK) (fun m' μ _ => by rw [hNcard]; exact hScaledEntryCases m' μ) hU
    (FiniteProbability.indep_const_unit hU.1) (y := fun _ => (0 : (w.core P).W'.M.F)) (fun _ _ => fixedByStabilizer_zero _)
    (((wi : ZMod (P : ℕ)) + ((a : ℕ) : ZMod (P : ℕ))⁻¹ : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  simp only [box_zero] at hcs
  rw [hNcard, show fibreInterp (P : ℕ) _ (fun _ => (0 : (w.core P).W'.M.F)) _ = 0 from EvaluationPoints.forty_sigma_le_two_hundred_sq _ _,
    box_zero] at hcs
  rw [hShiftedPointEq, hCoreEstimate, hcs, ← Core.pushforward_smul, smul_smul]
  have hInvKTMulK : ((k : ℝ≥0) * t)⁻¹ * (k : ℝ≥0) = t⁻¹ := by
    have hCardNe2 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    field_simp
  rw [hInvKTMulK, layered_pair_at_add_inv (w.sys P h7) hComparisonFirst hComparisonSecond (fun i μ _ => hGapEstimate i μ) hU wi a hAModNeZero, MetricCone.smul_box,
    ← Cone.layeredDigitSum_smul (w.sys P h7) hComparisonFirst _ hScaledMapNondeg, ← Cone.layeredDigitSum_smul (w.sys P h7) hComparisonSecond _ hETwoNondeg, hcone, hcone, ← Core.pushforward_add,
    (w.core P).isometry_pushforward.dist_eq]
  refine (dist_box_eq_of_compatible _ _ _ _).trans (le_trans (add_le_add ?_ ?_) hfin)
  · exact dist_layeredDigitSum_le (w.sys P h7) (isDecreasingProfile_smul3 hComparisonFirst _) hX hScaledMapNondeg hHPos (by linarith) (by linarith)
      (fun i μ => (upper_transfer_step_error hH π i μ).1) (fun i μ hNonzero => (upper_transfer_step_error hH π i μ).2 hNonzero)
  · exact dist_layeredDigitSum_le (w.sys P h7) (isDecreasingProfile_smul3 hComparisonSecond _) hY hETwoNondeg hHPos (by linarith) (by linarith)
      (fun i μ => (lower_transfer_step_error hH π i μ).1) (fun i μ hNonzero => (lower_transfer_step_error hH π i μ).2 hNonzero)

end ZetaTheory.WeightedStepFiberCompatibility.StageJointInput
