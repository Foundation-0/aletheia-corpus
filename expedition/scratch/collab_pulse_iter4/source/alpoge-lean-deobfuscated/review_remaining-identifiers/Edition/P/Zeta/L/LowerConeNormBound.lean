/- Reading edition
Assuming band approximants, shows the transferred energy minus a controlled error is
bounded by the norm of the cone input fiber at the point (1,0).
-/

module

public import P.Zeta.C.CopiedFamilyNormBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.WeightedStepFiberCompatibility

set_option maxHeartbeats 800000 in
theorem exists_lower_cone_norm_bound (hS : BandApproximantExists) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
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
    TransferCertificate.ApproxRegime S S₁ deltaR → deltaR ≤ (sc.T)⁻¹ → R ≤ S₁ / 2 → (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 →
    Real.log S₁ ≤ Θ → 1 ≤ Fintype.card σ →
    (∀ v v', (a : ℤ) * (ν v - ν v') + 1 ≠ 0) → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.scaledModuli a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (s : HasLocalProductExpansion w sc h η (scaledIndicatorWeights A f) q D R o ε) (R' : ℕ),
      (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤ R' →
      (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6) →
    ∀ (X₀ : SampleDomain → Box q), Uniform2 X₀ → ∀ (vectors : Fin k → w.A.M.F) (hz : ∀ v, LocalModels.IsIntegerStep (vectors v) R'),
      (∀ v, dist (vectors v) (t • (e.transformedFamily2 (ν v) s.y).Y X₀) ≤ t * (o + 3 * deltaR) + 4) →
      (∀ v, norm2 (vectors v) ≤ t * (Real.sqrt (IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (scaledIndicatorWeights A f))) +
          (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ))) ∧
      lam * (Real.sqrt (IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f))) -
          (ε + Θ ^ c₀ * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc))) * Real.sqrt (Fintype.card σ : ℝ)) ≤
        norm2 ((chartData hH.inj vectors R' hz).supportFiltration.eval2 ((1 : ℚ), 0)) := by
  obtain ⟨threshold, hI⟩ := controlled_approx_sheared_stack hS
  refine ⟨threshold + 2, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl Rest hPlCondition leftPart rightPart partData e f A q iq a aAux k ν Hn J ϖ lam t D R o ε S S₁ deltaR
    hH hScaleBounds2 hHeightAux14 hSup hlo hLogQGap hqz hZCastSucc2 hParameterAux2 hmLeTheta hEAux9 hErrorAux3 hApproxAux hRationalBounds hδr hRS hRadiusAux4 hDataEq hLeTheta hM1 hCoeffBound15 hErrorNonneg18 ho hε0 hkAux4
    hPowBound9 hOrderAux2 hLogQAux2 hU s R' hOneLeScale4 hRBound8 X₀ hXZero2 vectors hzI hDistToScaled
  classical
  have hT : PrimePowerApproximation.isAdmissible2 sc := hH.prime_power_scale_of_bounds
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hTLeTPow : sc.T ≤ sc.T ^ c := le_self_pow₀ hOneLeT (by omega)
  have ht : sc.T ≤ (t : ℝ) := hTLeTPow.trans hHeightAux14
  have hTRealPos : (0 : ℝ) < t := by linarith
  have hTNNRealPos : (0 : ℝ≥0) < t := by exact_mod_cast hTRealPos
  have hKPos : 0 < k := by have := hH.kLowerBound; omega
  have hOneLeCardSigma : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have hOneLeSqrtCard : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hOneLeCardSigma
  have hSqrtCardSq : Real.sqrt (Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt (by positivity)
  set s2 : ℝ := sc.T ^ (-(1 / 2 : ℝ)) with hSqrtAux2
  have hSTwoNonneg : 0 ≤ s2 := by positivity
  have hSTwoSqEqInvT : s2 ^ 2 = sc.T⁻¹ := by
    rw [hSqrtAux2, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num [Real.rpow_neg_one]
  have hHundredSTwoLeOOne : 100 * s2 ≤ o₁ sc := CopyNormBounds.hundred_inv_sqrt_le_o1 hT
  have hOOneNonneg : 0 ≤ o₁ sc := by unfold o₁ PrimePowerApproximation.lowDigitSum; positivity
  have hOOneLeOne : o₁ sc ≤ 1 := by
    unfold o₁ PrimePowerApproximation.lowDigitSum; exact Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num)
  have hOOneLeSqrt : o₁ sc ≤ Real.sqrt (o₁ sc) := by
    have h1 := Real.sqrt_le_sqrt hOOneLeOne
    rw [Real.sqrt_one] at h1
    calc o₁ sc = Real.sqrt (o₁ sc) * Real.sqrt (o₁ sc) := (Real.mul_self_sqrt hOOneNonneg).symm
      _ ≤ Real.sqrt (o₁ sc) * 1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (o₁ sc) := mul_one _
  have habs : 300 * sc.T⁻¹ ≤ o₁ sc := three_hundred_mul_delta_le_o_one hT le_rfl
  have hInvTNonneg : 0 ≤ sc.T⁻¹ := by positivity
  have hInvSmallTLeInvT : (t : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ hTPos ht
  have hTInvNonneg : 0 ≤ (t : ℝ)⁻¹ := by positivity
  have hTMulInv : (t : ℝ) * (t : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hTRealPos.ne'
  have hCardSigmaLeTRoot : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) hZCastSucc2) hParameterAux2
  have hTRootLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hCardLeT2 : (Fintype.card σ : ℝ) ≤ sc.T := hCardSigmaLeTRoot.trans hTRootLeT
  have hSqrtCardMulLeOne : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ 1 := by
    have h1 : (Real.sqrt (Fintype.card σ : ℝ) * s2) ^ 2 ≤ 1 := by
      rw [mul_pow, hSqrtCardSq, hSTwoSqEqInvT, ← div_eq_mul_inv, div_le_one hTPos]; exact hCardLeT2
    by_contra hc
    push_neg at hc
    have h2 := mul_lt_mul'' hc hc zero_le_one zero_le_one
    rw [sq] at h1
    linarith
  have hCardInvLeSqrtMul : (Fintype.card σ : ℝ) * sc.T⁻¹ ≤ Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    have h1 : (Fintype.card σ : ℝ) * sc.T⁻¹ = (Real.sqrt (Fintype.card σ : ℝ) * s2) ^ 2 := by
      rw [mul_pow, hSqrtCardSq, hSTwoSqEqInvT]
    rw [h1, sq]
    exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) hSTwoNonneg) hSqrtCardMulLeOne
  have hScaleEstimate := CopyNormBounds.varpi_le_two_sqrt_varpi hH.lowerBound7 hH.hWidthSq hH.hVarpiNonneg
  have hPl := CopyNormBounds.two_card_planes_le_card e
  have hSqrtTwoCardPlLeSqrtCard : Real.sqrt (2 * Fintype.card Pl : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_le_sqrt hPl

  have hPointwise5 := fun v => CopyNormBounds.copied_family_norm_le hH ht hOneLeCardSigma ho hδr s X₀ hXZero2 vectors hDistToScaled v
  have hFirstNodeBounds := hH.nodes ⟨0, hKPos⟩
  set wi : ℤ := ν ⟨0, hKPos⟩ with hwi
  have hWiNonneg : 0 ≤ wi := by have := hFirstNodeBounds.1; omega
  have hWiLeHn : (wi : ℝ) ≤ Hn := hFirstNodeBounds.2
  have hOneLeHn : (1 : ℝ) ≤ Hn := le_trans (by exact_mod_cast hFirstNodeBounds.1) hWiLeHn
  have hWiCondition : AdmissibleWeight a ν Hn wi := ⟨hWiNonneg, hWiLeHn, fun v => hCoeffBound15 _ v⟩
  have hOneLeH : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ hOneLeT) hScaleBounds2.threshold_le_half
  have hHTLeG : h * sc.T ≤ sc.G :=
    le_trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT) (by omega)) hScaleBounds2.scaleCondition
  have hTLeG : sc.T ≤ sc.G := le_trans (le_mul_of_one_le_left hTPos.le hOneLeH) hHTLeG
  have hHLeG : h ≤ sc.G := le_trans (le_mul_of_one_le_right (by linarith) hOneLeT) hHTLeG
  have hSmallTLeG : (t : ℝ) ≤ sc.G := hH.heightBound7.trans hHLeG
  have hTenLeG : (10 : ℝ) ≤ sc.G :=
    le_trans (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 5000 ≠ 0)) hT.1) hTLeG
  have hThousandLeGCube : (1000 : ℝ) ≤ sc.G ^ 3 := by
    calc (1000 : ℝ) = 10 ^ 3 := by norm_num
      _ ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) hTenLeG 3
  have hThousandGSqLeGFifth : 1000 * sc.G ^ 2 ≤ sc.G ^ 5 := by
    have : sc.G ^ 5 = sc.G ^ 2 * sc.G ^ 3 := by ring
    rw [this, mul_comm (1000 : ℝ)]; exact mul_le_mul_of_nonneg_left hThousandLeGCube (sq_nonneg _)
  set R'' : ℕ := ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 with hR''
  have hTMulGFifthNonneg : 0 ≤ (t : ℝ) * sc.G ^ 5 := by positivity
  have hRDoublePrimeLower : (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' := by
    rw [hR'']; push_cast; linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have hRDoublePrimeUpper : (R'' : ℝ) ≤ t * sc.G ^ 5 + 3 := by
    rw [hR'']; push_cast; linarith [Nat.ceil_lt_add_one hTMulGFifthNonneg]
  have hRDoublePrimeLeGPow : (R'' : ℝ) ≤ sc.G ^ 7 := by
    have hTMulGFifthLeGSixth : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 := by
      have := mul_le_mul_of_nonneg_right hSmallTLeG (by positivity : (0 : ℝ) ≤ sc.G ^ 5)
      calc (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 := this
        _ = sc.G ^ 6 := by ring
    have hOneLeGSixth : (1 : ℝ) ≤ sc.G ^ 6 := one_le_pow₀ (by linarith)
    have h7 : sc.G ^ 7 = sc.G * sc.G ^ 6 := by ring
    have hTenGSixthLeGGSixth : 10 * sc.G ^ 6 ≤ sc.G * sc.G ^ 6 := mul_le_mul_of_nonneg_right hTenLeG (by positivity)
    linarith
  have hGPowLeRDivT : sc.G ^ 5 ≤ (R'' : ℝ) / t := by
    rw [le_div_iff₀ hTRealPos]; linarith
  have hThreeLeLogT : (3 : ℝ) ≤ Real.log sc.T := by
    have h1 := Real.log_le_log (by positivity) hT.1
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    have h3 := Real.log_two_gt_d9
    push_cast at h1
    linarith
  have hThreeLeTheta : (3 : ℝ) ≤ Θ := hThreeLeLogT.trans hScaleBounds2.log_square_le_of_size
  have hThetaLeT : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hScaleBounds2.powerBound2
  have hSqrtCardLeT : Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T :=
    (CopyNormBounds.sqrt_le_self_of_one_le2 hOneLeCardSigma).trans hCardLeT2
  have hOneLeCardMulZ : (1 : ℝ) ≤ (Fintype.card σ : ℝ) * z := one_le_mul_of_one_le_of_one_le hOneLeCardSigma hZCastSucc2
  have hSqrtCardZLeT : Real.sqrt ((Fintype.card σ : ℝ) * z) ≤ sc.T :=
    (CopyNormBounds.sqrt_le_self_of_one_le2 hOneLeCardMulZ).trans (hParameterAux2.trans hTRootLeT)
  have hLogSOneNonneg : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hRLeThetaMulSqrtCard : R ≤ Θ * Real.sqrt (Fintype.card σ : ℝ) := by
    rwa [div_le_iff₀ (by linarith)] at hErrorAux3
  have hRLogSumLeGFifth : R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 := by
    have a1 : Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T * sc.T :=
      mul_le_mul hThetaLeT hSqrtCardLeT (Real.sqrt_nonneg _) hTPos.le
    have a2 : Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ sc.T * sc.T :=
      mul_le_mul hSqrtCardZLeT (hLeTheta.trans hThetaLeT) hLogSOneNonneg hTPos.le
    have a3 : sc.T * sc.T ≤ sc.G ^ 2 := by rw [sq]; exact mul_le_mul hTLeG hTLeG hTPos.le (by linarith)
    have hSquareLower : (1 : ℝ) ≤ sc.G ^ 2 := one_le_pow₀ (by linarith)
    linarith
  have hRPrimeLeDoublePrime : (R' : ℝ) ≤ R'' := by
    have := mul_le_mul_of_nonneg_left hRLogSumLeGFifth hTRealPos.le
    linarith
  have hRPrimeLeRDoublePrime : R' ≤ R'' := by exact_mod_cast hRPrimeLeDoublePrime

  have hRLogSumLeRPrimeDivT : R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ (R' : ℝ) / t := by
    rw [le_div_iff₀ hTRealPos]; linarith
  have hyR : ∀ v, HasUniformBoundedApproximation (e.transformedFamily2 (ν v) s.y) ((R' : ℝ) / t) (o + 3 * deltaR) := fun v =>
    ZetaTheory.SieveParams.FilteredShiftedMono.filteredShifted_mono_radius (filtered_shifted_of_witt_inputs (witt_inputs_shear_reweight e (ν v) hRationalBounds (fun α => (hqz α).2.1) hZCastSucc2 hRadiusAux4 hRS hDataEq s.rat)) hRLogSumLeRPrimeDivT
  set o' : ℝ := o + 3 * deltaR + (Fintype.card σ + 3) / sc.T with ho'
  have hOAddDeltaLe : o + 3 * deltaR ≤ o' := by rw [ho']; have : 0 ≤ ((Fintype.card σ : ℝ) + 3) / sc.T := by positivity
                                                linarith
  have hSOneNonneg : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) hRationalBounds.hBase3
  have hDeltaRNonneg : 0 ≤ deltaR := le_trans (by positivity) hRationalBounds.lo_le2
  have hCardRatioLeOPrime : ((Fintype.card σ : ℝ) + 3) / sc.T ≤ o' := by rw [ho']; linarith
  have hy : ∀ v, HasUniformBoundedApproximation (e.transformedFamily2 (ν v) s.y) ((R' : ℝ) / t) o' := fun v => CopyNormBounds.witt_filtered_shifted_mono_error (hyR v) hOAddDeltaLe
  have hSumLeRDoublePrimeDivT : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (R'' : ℝ) / t := by
    have hGCardLeGSq : sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left (hCardLeT2.trans hTLeG) (by linarith)
    have hSqrtCardLogTLeGSq : Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ sc.G * sc.G :=
      mul_le_mul (hSqrtCardLeT.trans hTLeG) ((by linarith [Real.log_le_sub_one_of_pos hTPos] : Real.log sc.T ≤ sc.T).trans hTLeG)
        hLogTNonneg (by linarith)
    have hSquareLower : (1 : ℝ) ≤ sc.G ^ 2 := one_le_pow₀ (by linarith)
    linarith
  have hy' : ∀ v, HasUniformBoundedApproximation (e.transformedFamily2 (ν v) (StructuralData.stack fun α => (s.ζ α).toStructuralData)) ((R'' : ℝ) / t) o' := fun v =>
    CopyNormBounds.witt_filtered_shifted_mono_error (ZetaTheory.SieveParams.FilteredShiftedMono.filteredShifted_mono_radius (filtered_shifted_shear_stack e s.ζ s.good (ν v) hT hCardSigmaLeTRoot) hSumLeRDoublePrimeDivT) hCardRatioLeOPrime
  obtain ⟨X, hX, -⟩ := exists_nondegenerate_indep (Box (e.scaledModuli a q)) hXZero2.1
  have hNodeEstimate := controlled_approx_transformed_shear hH.inj hH.admissibleScale_weightTarget wi hKPos hWiCondition.2.2 hTNNRealPos hRPrimeLeRDoublePrime hy hy' s.controlled_approx_of_same_point X hX
  have hcell : ∀ α, ∃ ζ : CellStableFamily w sc (e.scaledModuli a q α) ((transferredIndicatorWeights e h η lam A f α).toBoundedStep h η), PrimePowerApproximation.CellApproximationBounds ζ := by
    intro α
    refine (hSup _ (transferred_weights_within_bounds hH α)).2 (e.scaledModuli a q α) ?_ ?_
    · have := (hqz α).1
      have : 0 ≤ (c : ℝ) * Real.log sc.T := by positivity
      linarith
    · have h1 := (hqz α).2.2
      have h2 := hLogQAux2 α
      have h3 : 0 ≤ Real.log (q α) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
      have h4 : 0 ≤ Real.log Hn := Real.log_nonneg hOneLeHn
      have h5 : 0 ≤ (c : ℝ) * Real.log sc.T := by positivity
      linarith
  choose ζ' hζ' using hcell
  have hCIAddOneLeC : (threshold : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : threshold + 1 ≤ c)
  have hCILogTLe : (threshold : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by linarith) hLogTNonneg
  have hLogLowerBounds : ∀ α, zc + threshold * Real.log sc.T ≤ Real.log (q α) ∧ zc + threshold * Real.log sc.T ≤ Real.log (e.scaledModuli a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.scaledModuli a q α) ≤ z := by
    intro α
    have hQRealPos : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hCoordPos : (0 : ℝ) < e.scaledModuli a q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hqa : Real.log (e.scaledModuli a q α) ≤ Real.log 2 + Real.log (q α) := by
      rw [← Real.log_mul (by norm_num) hQRealPos.ne']
      exact Real.log_le_log hCoordPos (by exact_mod_cast CopyNormBounds.scaled_modulus_le_two_mul e hH.aPrime_le_add q α)
    have hScaleAux24 : Real.log 2 ≤ Real.log sc.T := by linarith [Real.log_two_lt_d9, hThreeLeLogT]
    have h1 := (hqz α).1
    have h2 : ((threshold : ℝ) + 1) * Real.log sc.T ≤ c * Real.log sc.T := mul_le_mul_of_nonneg_right hCIAddOneLeC hLogTNonneg
    exact ⟨by linarith, by linarith, (hqz α).2.1, (hqz α).2.2⟩
  have hLogQBounds : ∀ α, ((m : ℝ) + 1) * Real.log 5 + threshold * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + threshold * Real.log sc.T ≤ Real.log (e.scaledModuli a q α) := fun α =>
    ⟨by linarith [(hPowBound9 α).1], by linarith [(hPowBound9 α).2]⟩
  have hLogGapLower : ∀ α, 20 * Θ + threshold * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [hLogQAux2 α]
  have hTPowCILeT : sc.T ^ threshold ≤ (t : ℝ) := le_trans (pow_le_pow_right₀ hOneLeT (by omega)) hHeightAux14
  have hEnvironmentCI : ScaleBounds7 threshold Θ sc h η (Fintype.card σ) := ScaleBounds7.mono (by omega) hScaleBounds2
  have hId := hI hH hEnvironmentCI hTPowCILeT hmLeTheta hSup hWiCondition hRDoublePrimeLower hRDoublePrimeLeGPow hLogLowerBounds hParameterAux2 hlo hLogQGap hLogQBounds hOrderAux2 hLogGapLower hU hM1 s.ζ ζ' s.good hζ' X hX

  have hTransformEq : IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f)) =
      ∑ α, crossEnergy sc.n ((transferredIndicatorWeights e h η lam A f α).toBoundedStep h η) ((transferredIndicatorWeights e h η lam A f α).toBoundedStep h η) := rfl
  have hSqrtZetaBound : Real.sqrt (IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f))) ≤
      norm2 ((StructuralData.stack fun α => (ζ' α).toStructuralData).Y X) + Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    have h1 := (abs_le.1 (CopyNormBounds.stacked_norm_sq_near_energy hζ' hX)).1
    apply CopyNormBounds.sqrt_le_add_of_le_sq_add_sq (normOf_nonneg _) (by positivity)
    rw [mul_pow, hSqrtCardSq, hSTwoSqEqInvT, hTransformEq]
    have : (Fintype.card σ : ℝ) * (1 / sc.T) = Fintype.card σ * sc.T⁻¹ := by ring
    linarith
  set pt : ℤ × ℤ := ((a : ℤ) * wi + 1, (a : ℤ)) with offset10
  have hOneLeA : 1 ≤ a := hH.admissibleScale_weightTarget.1
  have hPtNeZero : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : ((a : ℤ) : ℚ) = 0 := by simpa [offset10] using congrArg Prod.snd h0
    have h2 : (a : ℤ) = 0 := by exact_mod_cast h1
    omega
  have hYNormBound : norm2 ((e.transformedShearFamily hH.inj wi t R' hH.admissibleScale_weightTarget s.y).Y X) ≤
      norm2 ((averagedStructuralData hH.inj pt t R' (fun v => e.transformedFamily2 (ν v) s.y)).Y fun o => e.ex a wi (X o)) + Real.sqrt (2 * Fintype.card Pl) * ϖ :=
    ZetaTheory.WeightedStepFiberCompatibility.SplitBoxComparison.transformed_norm_le_comparison_norm hH.admissibleScale_weightTarget hH.aPrime_le_add hWiNonneg hWiLeHn hOneLeHn hH.lowerBound7 hH.pairRatioLowerBound hH.hWidthSq
    hH.hVarpiNonneg hH.inj t R' s.y X hX
  have hLiftEstimate := normFromZero_eq_of_nondegenerate (averagedStructuralData hH.inj pt t R' (fun v => e.transformedFamily2 (ν v) s.y)) (fun o => e.ex a wi (X o)) X₀
    (nondegenerate_comp_balanced (e.ex_balanced hH.admissibleScale_weightTarget wi) X hX) hXZero2
  have hKTNormBound : ((k : ℝ) * t) * norm2 ((averagedStructuralData hH.inj pt t R' (fun v => e.transformedFamily2 (ν v) s.y)).Y X₀) ≤
      norm2 ((truncatedChartData hH.inj t R' (fun v => e.transformedFamily2 (ν v) s.y) X₀).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    change ((k : ℝ) * t) * norm2 (((k : ℝ≥0) * t)⁻¹ •
      ((truncatedChartData hH.inj t R' (fun v => e.transformedFamily2 (ν v) s.y) X₀).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).center2) ≤ _
    rw [normOf_smul]
    have hKTNeZero : ((k : ℝ) * t) ≠ 0 := by positivity
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hKTNeZero, one_mul]
    exact Filtration2.norm_truncation_le (mass_sub_eq_one w.A) _
  have hDistBound : ∀ v, dist (vectors v) (LocalModels.normalizeTrunc R' (t • (e.transformedFamily2 (ν v) s.y).Y X₀)) ≤ 3 * (t * (o + 3 * deltaR)) + 5 := by
    intro v
    obtain ⟨u, hu, hdu⟩ := hyR v X₀ hXZero2
    have h1 := ZetaTheory.ChartLift2.StackAux.dist_smul_normalizeTrunc_le hTNNRealPos hu hdu
    have h2 := hDistToScaled v
    linarith [dist_triangle (vectors v) (t • (e.transformedFamily2 (ν v) s.y).Y X₀) (LocalModels.normalizeTrunc R' (t • (e.transformedFamily2 (ν v) s.y).Y X₀))]
  have hdist : dist ((chartData hH.inj vectors R' hzI).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((truncatedChartData hH.inj t R' (fun v => e.transformedFamily2 (ν v) s.y) X₀).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤
      ∑ v, dist (vectors v) (LocalModels.normalizeTrunc R' (t • (e.transformedFamily2 (ν v) s.y).Y X₀)) :=
    LocalModels.dist_supportFiltration_eval_le (chartData hH.inj vectors R' hzI) (truncatedChartData hH.inj t R' (fun v => e.transformedFamily2 (ν v) s.y) X₀) rfl _ hPtNeZero
  have hsum : ∑ v, dist (vectors v) (LocalModels.normalizeTrunc R' (t • (e.transformedFamily2 (ν v) s.y).Y X₀)) ≤ k * (3 * (t * (o + 3 * deltaR)) + 5) := by
    refine (Finset.sum_le_sum fun v _ => hDistBound v).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfeq : norm2 ((chartData hH.inj vectors R' hzI).supportFiltration.eval2 ((1 : ℚ), 0)) =
      norm2 ((chartData hH.inj vectors R' hzI).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    rw [(chartData hH.inj vectors R' hzI).supportFiltration.norm_genericFiber_eq_sqrt_pairing (p := ((1 : ℚ), 0)) (by simp),
      (chartData hH.inj vectors R' hzI).supportFiltration.norm_genericFiber_eq_sqrt_pairing (p := ((pt.1 : ℚ), (pt.2 : ℚ))) hPtNeZero]
  have hPointEstimate := CopyNormBounds.norm_le_norm_add_dist2 ((truncatedChartData hH.inj t R' (fun v => e.transformedFamily2 (ν v) s.y) X₀).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)))
    ((chartData hH.inj vectors R' hzI).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)))
  rw [dist_comm] at hPointEstimate
  have hc1 := CopyNormBounds.norm_le_norm_add_dist2 ((e.transformedShearFamily hH.inj wi t R'' hH.admissibleScale_weightTarget (StructuralData.stack fun α => (s.ζ α).toStructuralData)).Y X)
    ((e.transformedShearFamily hH.inj wi t R' hH.admissibleScale_weightTarget s.y).Y X)
  rw [dist_comm] at hc1
  have hFamilyYEstimate := CopyNormBounds.norm_le_norm_add_dist2 ((StructuralData.stack fun α => (ζ' α).toStructuralData).Y X)
    ((e.transformedShearFamily hH.inj wi t R'' hH.admissibleScale_weightTarget (StructuralData.stack fun α => (s.ζ α).toStructuralData)).Y X)
  rw [dist_comm] at hFamilyYEstimate

  have hErrorMulSqrtCardNonneg : 0 ≤ (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) := by
    have : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hH.etaPos.le _
    positivity
  have hSqrtCardNonneg := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have f1 : Real.sqrt (2 * Fintype.card Pl) * ϖ ≤ Real.sqrt (Fintype.card σ : ℝ) * ϖ :=
    mul_le_mul_of_nonneg_right hSqrtTwoCardPlLeSqrtCard hH.hVarpiNonneg
  have f2 : Real.sqrt (Fintype.card σ : ℝ) * ϖ ≤ Real.sqrt (Fintype.card σ : ℝ) * (2 * Real.sqrt ϖ) :=
    mul_le_mul_of_nonneg_left hScaleEstimate hSqrtCardNonneg
  have hInvTLeCardMulInvT : sc.T⁻¹ ≤ (Fintype.card σ : ℝ) * sc.T⁻¹ := le_mul_of_one_le_left hInvTNonneg hOneLeCardSigma
  have hCardAddThreeDivT : ((Fintype.card σ : ℝ) + 3) / sc.T = (Fintype.card σ : ℝ) * sc.T⁻¹ + 3 * sc.T⁻¹ := by
    rw [div_eq_mul_inv]; ring
  have hSqrtCardSTwoBound : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ Real.sqrt (Fintype.card σ : ℝ) * (o₁ sc / 100) :=
    mul_le_mul_of_nonneg_left (by linarith) hSqrtCardNonneg
  have hSqrtCardOOneLeSqrtProd : Real.sqrt (Fintype.card σ : ℝ) * o₁ sc ≤ Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt (o₁ sc) :=
    mul_le_mul_of_nonneg_left hOOneLeSqrt hSqrtCardNonneg
  have hSqrtOOneLeSqrtCardMul : Real.sqrt (o₁ sc) ≤ Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt (o₁ sc) :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) hOneLeSqrtCard
  have hSqrtCardEtaRootNonneg : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) * η ^ (1 / 4 : ℝ) :=
    mul_nonneg hSqrtCardNonneg (Real.rpow_nonneg hH.etaPos.le _)
  have hOneLeThetaPow : (1 : ℝ) ≤ Θ ^ threshold := one_le_pow₀ (by linarith)
  have hThetaPowAddTwoLePow : Θ ^ threshold + 2 ≤ Θ ^ (threshold + 2) := by
    have hNineLeThetaSq : 9 ≤ Θ ^ 2 := by have := mul_le_mul hThreeLeTheta hThreeLeTheta (by norm_num) (by linarith); rw [sq]; linarith
    have := mul_le_mul_of_nonneg_left hNineLeThetaSq (by linarith : (0 : ℝ) ≤ Θ ^ threshold)
    rw [pow_add]; linarith
  have hScaledBound := mul_le_mul_of_nonneg_right hThetaPowAddTwoLePow hErrorMulSqrtCardNonneg
  have hTenDivTEqMulInv : (10 : ℝ) / t = 10 * (t : ℝ)⁻¹ := div_eq_mul_inv _ _
  have hLogNCopy := hNodeEstimate
  have hId' := hId
  have hC : Real.sqrt (IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f))) -
      (ε + Θ ^ (threshold + 2) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc))) * Real.sqrt (Fintype.card σ : ℝ) ≤
      norm2 ((averagedStructuralData hH.inj pt t R' (fun v => e.transformedFamily2 (ν v) s.y)).Y X₀) - (3 * (o + 3 * deltaR) + 5 * (t : ℝ)⁻¹) := by
    rw [ho'] at hLogNCopy
    rw [hTenDivTEqMulInv] at hLogNCopy
    rw [hCardAddThreeDivT] at hLogNCopy
    linarith only [hSqrtZetaBound, hFamilyYEstimate, hId', hc1, hLogNCopy, hYNormBound, hLiftEstimate, f1, f2, hInvTLeCardMulInvT, hCardInvLeSqrtMul, hSqrtCardSTwoBound, hSqrtCardOOneLeSqrtProd, hSqrtOOneLeSqrtCardMul, hSqrtCardEtaRootNonneg, hScaledBound, ho, hδr, hInvSmallTLeInvT,
      habs, hHundredSTwoLeOOne, hOOneLeSqrt, hInvTNonneg, hSTwoNonneg, hOOneNonneg]
  have hLamNonneg : 0 ≤ lam := by rw [hH.logBalancedWordCount_eq_sum]; positivity
  have hfin := mul_le_mul_of_nonneg_left hC hLamNonneg
  have hLamMulEqKTMul : ∀ N : ℝ, lam * N = (k : ℝ) * t * N := fun N => by rw [hH.logBalancedWordCount_eq_sum]
  have hLamMulNormEq := hLamMulEqKTMul (norm2 ((averagedStructuralData hH.inj pt t R' (fun v => e.transformedFamily2 (ν v) s.y)).Y X₀))
  have hScaleAux24 : lam * (3 * (o + 3 * deltaR) + 5 * (t : ℝ)⁻¹) = (k : ℝ) * (3 * (t * (o + 3 * deltaR)) + 5) := by
    rw [hH.logBalancedWordCount_eq_sum]; linear_combination (5 * (k : ℝ)) * hTMulInv
  refine ⟨hPointwise5, ?_⟩
  linarith only [hfin, hLamMulNormEq, hScaleAux24, hfeq, hPointEstimate, hdist, hsum, hKTNormBound]

end ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2
