/- Reading edition
States that a lifted state lies in an approximation regime with explicit logarithmic
parameters, and proves it via a generic fiber height bound with a large constant.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.W.WidePreimageInputPreservation
public import P.Zeta.C.CoordinateTransformWittInputs
public import P.Zeta.G.GenericFiberHeightBound
public import P.Zeta.S.SaturatedFamilyApproximation
public import P.Zeta.S.ScaleBudgetArithmetic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

def approxRegimeBoundClaim : Prop :=
  ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {stepFamily : Φ × Fin (r + 1) → WeightSystem} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e scaleR S₁ deltaR z : ℝ} {R₀ : ℕ},
    ParameterSet h η β r k₀ → PrimePowerApproximation.isAdmissible2 sc → 1 ≤ h →
    ∀ s : DefectVanishesOn.BlockApproximationData w sc h η β r Φ q q₁ stepFamily k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    TransferCertificate.ApproxRegime scaleR S₁ deltaR → Real.log q ≤ z → 1 ≤ z →
    scaledHeight2 h * shiftedLevelCount β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (segmentDegree β r + 1) + C * Real.sqrt (segmentDegree β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * shiftedLevelCount β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (segmentDegree β r + 1) ≤ S₁ → shiftedLevelCount β r * (segmentDegree β r + 1) ^ 2 * D ≤ scaleR / 10 ^ 10 → 0 ≤ R → 0 ≤ o →
    HasUniformPathApproximation (threePointCombination h q' R₀ (stackScaledComap (β := β) s.y)) (R₀ / (scaledHeight2 h * shiftedLevelCount β r) + C * (Real.sqrt (segmentDegree β r + 1) * o + deltaR + 1))
      ((∑ l, (levelFraction β r l : ℝ)) * D + C * scaledHeight2 h * shiftedLevelCount β r * (segmentDegree β r + 1) * (ν + o + 1) ^ 2 +
        C * R₀ * Real.log (2 * R₀) / (scaledHeight2 h * shiftedLevelCount β r) + C * (segmentDegree β r + 1) ^ 2 * S₁ ^ 6 * Real.log scaleR)
      (C * (Real.sqrt (segmentDegree β r + 1) * o + deltaR + 1 / (scaledHeight2 h * shiftedLevelCount β r)))

theorem approx_regime_bound : approxRegimeBoundClaim := by
  obtain ⟨boundConstant, hCf⟩ := GenericFiberHeight.exists_chart_generic_fiber_degree_bound
  refine ⟨10 ^ 40 * (|boundConstant| + 1), ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ stepFamily k₀ D R o ν lo U δ δ₁ S Λ e scaleR S₁ deltaR z R₀ hnum _ hNumAux s _ _
    hParams16 hlq hOneLeZ5 hR₀ _ hS₁ hDataEq hSizePos2 hONonneg
  have hBaseLeScaledConstant : (10 : ℝ) ^ 40 ≤ 10 ^ 40 * (|boundConstant| + 1) := by linarith [abs_nonneg boundConstant]
  have hK0 : (0 : ℝ) ≤ 10 ^ 40 * (|boundConstant| + 1) := by linarith
  have hr1 : 1 ≤ r := hnum.one_le_r
  have hOneLeCastR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hRhoNonneg : (0 : ℝ) ≤ (segmentDegree β r : ℝ) := Nat.cast_nonneg _
  have hTwoLeRho : (2 : ℝ) ≤ (shiftedLevelCount β r : ℝ) := by unfold shiftedLevelCount; push_cast; linarith
  have ha : 7 / 5 ≤ scaledHeight2 h := by unfold scaledHeight2; linarith
  have hOneLeScaledRho : 1 ≤ scaledHeight2 h * (shiftedLevelCount β r : ℝ) := by
    have := mul_le_mul ha hTwoLeRho (by norm_num) (by linarith); linarith
  have hnn : 0 ≤ scaledHeight2 h * (shiftedLevelCount β r : ℝ) := by linarith
  have htc : ((Real.toNNReal (scaledHeight2 h * (shiftedLevelCount β r : ℝ)) : ℝ≥0) : ℝ) = scaledHeight2 h * (shiftedLevelCount β r : ℝ) :=
    Real.coe_toNNReal _ hnn
  have hOneLeNNRealScaledRho : (1 : ℝ≥0) ≤ Real.toNNReal (scaledHeight2 h * (shiftedLevelCount β r : ℝ)) := by
    rw [← NNReal.coe_le_coe, htc]; simpa using hOneLeScaledRho
  have hδ1 := hParams16.hInvLeOne
  have hParameterBound := hParams16.hBase3
  have hDeltaRPos : 0 < deltaR := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hParams16.lo_le2
  have hLogSOneNonneg : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hLogSNonneg : 0 ≤ Real.log scaleR := Real.log_nonneg (by linarith [hParams16.hHundredLe7])
  have hProductCardNonneg : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := Nat.cast_nonneg _
  have hSqrtCardZNonneg := Real.sqrt_nonneg ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1)
  have hSqrtMulLogNonneg : 0 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁ := mul_nonneg hSqrtCardZNonneg hLogSOneNonneg
  have hB1 : 1 ≤ Real.sqrt ((segmentDegree β r : ℝ) + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (segmentDegree β r : ℝ) + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have hWeightSumNonneg : 0 ≤ ∑ l, (levelFraction β r l : ℝ) := Finset.sum_nonneg fun l _ => NNReal.coe_nonneg _
  obtain ⟨hw1, hWeightAux, hσ1, hLeS, hScaleAux2, hRS, hProdAux, hLocalAux, hSigmaAux⟩ := ScaleBudgetLemmas.scale_parameter_bounds2 hBaseLeScaledConstant hTwoLeRho hRhoNonneg hProductCardNonneg hOneLeZ5 hSizePos2 hWeightSumNonneg
    (ScaleBudgetLemmas.sum_wide_coefficients_le β r) hParams16 hS₁ hDataEq
  have hRatWeight := WidePreimageInputs.widePreimage_preserves_inputs (β := β) hParams16 hw1 hWeightAux s.rat
  have hH : Real.log (∏ _α : GridParameters Φ β r, (q : ℝ)) ≤
      Real.sqrt (((segmentDegree β r : ℝ) + 1) * ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1)) ^ 2 := by
    have hc : Fintype.card (GridParameters Φ β r) = Fintype.card (Φ × Fin (r + 1)) * (segmentDegree β r + 1) := by
      show Fintype.card ((Φ × Fin (r + 1)) × Fin (segmentDegree β r + 1)) = _
      rw [Fintype.card_prod, Fintype.card_fin]
    have hCardZAddOneNonneg : 0 ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 := by
      have := mul_nonneg hProductCardNonneg (by linarith : (0 : ℝ) ≤ z); linarith
    rw [Finset.prod_const, Finset.card_univ, hc, Real.log_pow, Real.sq_sqrt (mul_nonneg (by linarith) hCardZAddOneNonneg)]
    push_cast
    have := mul_le_mul_of_nonneg_left hlq (mul_nonneg hProductCardNonneg (by linarith : (0 : ℝ) ≤ (segmentDegree β r : ℝ) + 1))
    linarith
  have hThreePointEstimates := fun i : Fin 3 =>
    WideScaleCoordinateInputs.witt_poly_inputs_coordinate_map hParams16 (some (threePoints i)) q' hr1 hσ1 hLeS hH hScaleAux2 hRS hProdAux hLocalAux hRatWeight
  by_cases hX : ∃ X₀ : SampleDomain → WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => q'), Uniform2 X₀
  swap
  · intro X hXWitness
    exact absurd ⟨X, hXWitness⟩ hX
  obtain ⟨X₀, hXSpec⟩ := hX
  have hX1 : 1 ≤ R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁ := by linarith
  obtain ⟨zVec, hz, hfin, hDz, hdist, hTransferAux⟩ := TransferCertificate.exists_saturated_approx_inputs (k := 3) (by norm_num) threePoints_injective hOneLeNNRealScaledRho
    (R₀ := R₀) hThreePointEstimates (by
      rw [htc]
      linarith [ScaleBudgetLemmas.radius_budget_le (R := R) hOneLeScaledRho hBaseLeScaledConstant hRhoNonneg hX1 hB1 hONonneg hδ1 (by linarith) hSigmaAux hR₀]) X₀ hXSpec
  have hcp : admissiblePoint threePoints ((0 : ℤ), (1 : ℤ)) := ⟨by norm_num, fun v => by fin_cases v <;> simp [threePoints]⟩
  have hScaledProductNonneg : 0 ≤ scaledHeight2 h * (shiftedLevelCount β r : ℝ) * (10 ^ 40 * (|boundConstant| + 1) *
      (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) * ((segmentDegree β r : ℝ) + 1) +
      10 ^ 40 * (|boundConstant| + 1) * Real.sqrt ((segmentDegree β r : ℝ) + 1) * (o + 1)) :=
    mul_nonneg hnn (add_nonneg (mul_nonneg (mul_nonneg hK0 (by linarith)) (by linarith))
      (mul_nonneg (mul_nonneg hK0 (by linarith)) (by linarith)))
  have hTwoLeCastRZero : (2 : ℝ) ≤ R₀ := by linarith
  have hOneLeRZero : 1 ≤ R₀ := by exact_mod_cast (show (1 : ℝ) ≤ R₀ by linarith)
  have hF := hCf w threePoints_injective zVec R₀ hz hfin (by norm_num) hOneLeRZero 2 (by norm_num)
    (fun v => by fin_cases v <;> simp [threePoints]) (fun v => by fin_cases v <;> simp [threePoints])
  obtain ⟨M, hMDef⟩ : ∃ M : ℝ, M = scaledHeight2 h * (shiftedLevelCount β r : ℝ) * (Real.sqrt ((segmentDegree β r : ℝ) + 1) * ν +
      (Real.sqrt ((segmentDegree β r : ℝ) + 1) * o + deltaR + 6 * deltaR)) + 4 := ⟨_, rfl⟩
  have hNuNonneg : 0 ≤ ν := le_trans (by unfold familyNorm; split_ifs; exacts [dist_nonneg, le_rfl]) s.norm_le_of_boundedBy
  have hnz : ∀ v, dist (zVec v) 0 ≤ M := by
    intro v
    have h1 : dist (zVec v) (_ • (coordinateSetoid (β := β) (some (threePoints v)) q' (stackScaledComap (β := β) s.y)).Y X₀) ≤ _ := hdist v
    rw [htc] at h1
    have hY := MetricCone.dist_scale (Real.toNNReal (scaledHeight2 h * (shiftedLevelCount β r : ℝ))) 0
      ((coordinateSetoid (β := β) (some (threePoints v)) q' (stackScaledComap (β := β) s.y)).Y X₀)
    rw [MetricCone.zero_smul', NNReal.coe_zero, sub_zero, htc, abs_of_nonneg hnn] at hY
    have hUnselectedFactorEq : familyNorm (coordinateSetoid (β := β) (some (threePoints v)) q' (stackScaledComap (β := β) s.y)) =
        dist ((coordinateSetoid (β := β) (some (threePoints v)) q' (stackScaledComap (β := β) s.y)).Y X₀) 0 := unselectedFactor_eq_normFromZero _ X₀ hXSpec
    have h3 : familyNorm (coordinateSetoid (β := β) (some (threePoints v)) q' (stackScaledComap (β := β) s.y)) ≤ Real.sqrt ((segmentDegree β r : ℝ) + 1) * ν :=
      (ScaleBudgetLemmas.unselectedFactor_coordinate_bound hr1 _ q' _).trans ((WidePreimageInputs.unselectedFactor_widePreimage (β := β) s.y).trans
        (mul_le_mul_of_nonneg_left s.norm_le_of_boundedBy (Real.sqrt_nonneg _)))
    have h4 := dist_triangle (zVec v)
      ((Real.toNNReal (scaledHeight2 h * (shiftedLevelCount β r : ℝ))) • (coordinateSetoid (β := β) (some (threePoints v)) q' (stackScaledComap (β := β) s.y)).Y X₀) 0
    have h5 := mul_le_mul_of_nonneg_left h3 hnn
    rw [hUnselectedFactorEq] at h5
    rw [hMDef]
    linarith
  have hMNonneg : 0 ≤ M := le_trans dist_nonneg (hnz 0)
  have hSumNormSqLe : ∑ v, norm2 (zVec v) ^ 2 ≤ 3 * M ^ 2 := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun v => norm2 (zVec v) ^ 2) (M ^ 2) (fun v _ => by
      show dist (zVec v) 0 ^ 2 ≤ M ^ 2
      rw [sq, sq]; exact mul_self_le_mul_self dist_nonneg (hnz v))
    simpa using this
  have hSqSumNonneg : 0 ≤ ∑ v, norm2 (zVec v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hSumDLeCardMul := Finset.sum_le_card_nsmul Finset.univ (fun v => w.d.D (zVec v)) _ (fun v _ => hDz v)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, htc] at hSumDLeCardMul
  have hLogFourNonneg : 0 ≤ Real.log (2 * ((2 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
  have hLogFourLe : Real.log (2 * ((2 : ℕ) : ℝ)) ≤ 7 / 5 := by
    have e : Real.log (2 * ((2 : ℕ) : ℝ)) = Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [e]; linarith [Real.log_two_lt_d9]
  have hLogSixRNonneg : 0 ≤ Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := Real.log_nonneg (by push_cast; linarith)
  have hLogSixRLe : Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤ 2 * Real.log (2 * R₀) := by
    have e : (2 : ℝ) * ((3 : ℕ) : ℝ) * R₀ = 3 * (2 * R₀) := by push_cast; ring
    rw [e, Real.log_mul (by norm_num) (ne_of_gt (by linarith))]
    have := Real.log_le_log (by norm_num) (show (3 : ℝ) ≤ 2 * R₀ by linarith)
    linarith
  have hSPowMulLogNonneg : 0 ≤ S₁ ^ 6 * Real.log scaleR := mul_nonneg (by positivity) hLogSNonneg
  have key := ScaleBudgetLemmas.boxScale_div_le_bound (t := scaledHeight2 h * (shiftedLevelCount β r : ℝ)) (r' := (segmentDegree β r : ℝ))
    (weightSum7 := (∑ l, (levelFraction β r l : ℝ)) * D) (logFactor3 := S₁ ^ 6 * Real.log scaleR) (by norm_num) hOneLeScaledRho le_rfl hB1
    (Real.sq_sqrt (by linarith)) hNuNonneg hONonneg hδ1 hTwoLeCastRZero hSPowMulLogNonneg hLogFourNonneg hLogFourLe hLogSixRNonneg hLogSixRLe hSqSumNonneg hMNonneg hMDef.le hSumNormSqLe
    (by linarith) hF
  have hTransferPairEq : threePointCombination h q' R₀ (stackScaledComap (β := β) s.y) = TransferCertificate.averagedStructuralData threePoints_injective (0, 1)
      (Real.toNNReal (scaledHeight2 h * (shiftedLevelCount β r : ℝ))) R₀ (fun i => coordinateSetoid (β := β) (some (threePoints i)) q' (stackScaledComap (β := β) s.y)) :=
    rfl
  rw [hTransferPairEq]
  have hc := hTransferAux (0, 1) hcp
  simp only [Int.cast_zero, Int.cast_one, htc] at hc
  have hSqrtMulONonneg : 0 ≤ Real.sqrt ((segmentDegree β r : ℝ) + 1) * o := mul_nonneg (by linarith) hONonneg
  have h1t : 0 ≤ 1 / (scaledHeight2 h * (shiftedLevelCount β r : ℝ)) := by positivity
  refine pathApprox_mono hc ?_ ?_ ?_
  · have := div_le_self (by norm_num : (0 : ℝ) ≤ 5) hOneLeScaledRho
    have := mul_le_mul_of_nonneg_right (show (7 : ℝ) ≤ 10 ^ 40 * (|boundConstant| + 1) by linarith)
      (show 0 ≤ Real.sqrt ((segmentDegree β r : ℝ) + 1) * o + deltaR + 1 by linarith)
    linarith
  · linarith
  · have e : 10 / (scaledHeight2 h * (shiftedLevelCount β r : ℝ)) = 10 * (1 / (scaledHeight2 h * (shiftedLevelCount β r : ℝ))) := by ring
    have := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ 10 ^ 40 * (|boundConstant| + 1) by linarith)
      (show 0 ≤ Real.sqrt ((segmentDegree β r : ℝ) + 1) * o + deltaR + 1 / (scaledHeight2 h * (shiftedLevelCount β r : ℝ)) by linarith)
    linarith

end ZetaTheory.SieveParams
