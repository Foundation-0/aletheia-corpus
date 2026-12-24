/- Reading edition
States a wide-scale approximation claim with explicit error terms in the low digit sum and
η√(rΘ), proves helper facts about controlled approximation, and derives the claim from an
auxiliary version with a nonnegative constant.
-/

module
public import P.Zeta.L.LiftedStepFamilyWeights
public import P.Zeta.S.StableLeadForGoodPrimes
public import P.Zeta.S.ScaleParameterChecks
public import P.Zeta.F.FilteredShiftedRadiusMonotone
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.C.ControlledApproximationStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

def wideScaleApproxClaim : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {stepFamily : Φ × Fin (r + 1) → WeightSystem} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {R₀ : ℕ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    (∀ α j k, (stepFamily α j k : ℝ) ≤ r * ((stepFamily α j k : ℝ) - stepFamily α (j + 1) k)) →
    (∀ α j k, stepFamily α j k ≤ DefectVanishesOn.extendedProfile3 r η k₀ α.2 j k) → (∀ α j k, ¬ DefectVanishesOn.insideCentralWindow η k → stepFamily α j k = 0) →
    (∀ α j k, DefectVanishesOn.overlapsBetaWindow η β k → stepFamily α j k = DefectVanishesOn.shiftedRampWeight r α.2 j k) →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q' ≤ Q → sc.T ^ C ≤ Q' → radius3 ≤ Real.log Q → Real.log Q ≤ US → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' →
    2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.VanishingWeights sc Q ((stepFamily α).toBoundedStep h η),
      ∀ J' : ∀ x : GridParameters Φ β r, w.VanishingWeights sc Q' ((liftedStepFamily (β := β) h η stepFamily x).toBoundedStep h η),
        ControlledApprox (threePointCombination h Q' R₀ (stackScaledComap (β := β) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)))
          (StructuralData.stack fun x => (J' x).toRationalApproximantFamily.toStructuralData) ((C * PrimePowerApproximation.lowDigitSum sc 7 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (GridParameters Φ β r)) + C * PrimePowerApproximation.lowDigitSum sc 7 + C / (scaledHeight2 h * shiftedLevelCount β r))

namespace WideScaleApprox

theorem controlled_trans {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y y' y'' : StructuralData w Γ} {e e' : ℝ} (h : ControlledApprox y y' e)
    (h' : ControlledApprox y' y'' e') : ControlledApprox y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem controlled_of_smul_one {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y y' : StructuralData w Γ} {e : ℝ}
    (h : ControlledApprox y (StructuralData.smul 1 y') e) : ControlledApprox y y' e := fun X hX => by
  have h1 : (StructuralData.smul 1 y').Y X = y'.Y X := one_smul _ _
  have := h X hX
  rwa [h1] at this

theorem lowDigitSum_five_le {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) : PrimePowerApproximation.lowDigitSum sc 5 ≤ 1 / 100 := by
  have hT : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hScaled8.1
  have hTRootGe100 : (100 : ℝ) ≤ sc.T ^ (((243 : ℕ) : ℝ)⁻¹) := by
    have h1 : (100 : ℝ) ^ 243 ≤ sc.T := by
      refine le_trans ?_ hScaled8.1
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (((243 : ℕ) : ℝ)⁻¹))
    rwa [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at this
  unfold PrimePowerApproximation.lowDigitSum
  rw [show -((1 / 3 : ℝ) ^ 5) = -(((243 : ℕ) : ℝ)⁻¹) by norm_num, Real.rpow_neg hT.le, one_div]
  exact inv_anti₀ (by norm_num) hTRootGe100

set_option maxHeartbeats 800000 in
theorem wide_scale_approx_aux : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ} {stepFamily : Φ × Fin (r + 1) → WeightSystem} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {R₀ : ℕ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    (∀ α j k, (stepFamily α j k : ℝ) ≤ r * ((stepFamily α j k : ℝ) - stepFamily α (j + 1) k)) →
    (∀ α j k, stepFamily α j k ≤ DefectVanishesOn.extendedProfile3 r η k₀ α.2 j k) → (∀ α j k, ¬ DefectVanishesOn.insideCentralWindow η k → stepFamily α j k = 0) →
    (∀ α j k, DefectVanishesOn.overlapsBetaWindow η β k → stepFamily α j k = DefectVanishesOn.shiftedRampWeight r α.2 j k) →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q' ≤ Q → sc.T ^ C ≤ Q' → radius3 ≤ Real.log Q → Real.log Q ≤ US →
    10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' → 2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.VanishingWeights sc Q ((stepFamily α).toBoundedStep h η),
      ∀ J' : ∀ x : GridParameters Φ β r, w.VanishingWeights sc Q' ((liftedStepFamily (β := β) h η stepFamily x).toBoundedStep h η),
        ControlledApprox (threePointCombination h Q' R₀ (stackScaledComap (β := β) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)))
          (StructuralData.stack fun x => (J' x).toRationalApproximantFamily.toStructuralData) ((C * PrimePowerApproximation.lowDigitSum sc 5 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (GridParameters Φ β r)) +
            C * PrimePowerApproximation.lowDigitSum sc 7 + C / (scaledHeight2 h * shiftedLevelCount β r)) := by
  obtain ⟨constA, hA⟩ := StepFamilyLift.exists_lifted_weighted_sections
  obtain ⟨degBound, boxBound, hB⟩ := StableLeadForGoodPrimes.gradedMatrixAction
  obtain ⟨cS, hS⟩ := ScaleParameterChecks.exists_scale_and_low_digit_sum_bounds
  refine ⟨max constA (max degBound cS), max boxBound 0 + 100, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc stepFamily Q Q' _ _ R₀ hN hR hst hle hIndexSumLeK hRatioLower2 hScaledQLe hQBound11 hRegular31 hLogQLe18
    hq₀ hLogQLe5 hR₀ hR0Bound2 J J'
  have hRA := hR.mono (le_max_left constA (max degBound cS))
  have hRMono := hR.mono ((le_max_left degBound cS).trans (le_max_right constA (max degBound cS)))
  have hRS := hR.mono ((le_max_right degBound cS).trans (le_max_right constA (max degBound cS)))
  obtain ⟨hTPos, hTLeScaledT, hScaledTLeG, hGPowLeLambda, hCLogT, hDigitSumMono, h2t, hLowDigit2⟩ := hS hN hRS.env hRS.hSizeLeTheta hRS.hInvBetaLeTheta
  obtain ⟨hApprox, hApproxBound⟩ := hA hN hRA hst hle hIndexSumLeK hRegular31 hLogQLe18 J
  have hScaled8 : PrimePowerApproximation.isAdmissible2 sc := hR.env.prime_power_scale_of_bounds
  have hTPos2 : 0 < sc.T := lt_of_lt_of_le (by positivity) hScaled8.1
  have hLogQLeRoot : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := hLogQLe18.trans hR.hUSLe
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hScaled8.1
  have hQPrimePos : (0 : ℝ) < Q' := Nat.cast_pos.mpr (NeZero.pos Q')
  have hQPrimeLeQ2 : (Q' : ℝ) ≤ Q := by
    refine le_trans ?_ hScaledQLe
    have h4 : (1 : ℝ) ≤ 4 ^ segmentDegree β r := one_le_pow₀ (by norm_num)
    have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT5
    have hr1 : (1 : ℝ) ≤ (segmentDegree β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (segmentDegree β r)]
    have h1 : (1 : ℝ) ≤ 4 ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this hOneLeTPowTen zero_le_one (by linarith)
      linarith
    nlinarith
  have hLogSumLe : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_le_log hQPrimePos hQPrimeLeQ2
    linarith
  have hnm : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.hMLePow
  have hToNNRealPos : 0 < Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) := NNReal.coe_pos.mp (hTPos2.trans_le hTLeScaledT)
  have hCountPos : (0 : ℝ) < shiftedLevelCount β r := Nat.cast_pos.mpr (by have := hN.one_le_r; unfold shiftedLevelCount; omega)
  have hScaledRhoLower : 0 ≤ scaledHeight2 h * shiftedLevelCount β r := mul_nonneg (by unfold scaledHeight2; linarith [hN.h_pos]) hCountPos.le
  have hZeroOnePair : admissiblePoint threePoints (0, 1) := by
    refine ⟨by decide, fun v => ?_⟩
    fin_cases v <;> simp [threePoints]
  have hnd : ∀ (i : Fin 3) (u : ℤ), (some (threePoints i) : IntegralProjectivePoint) = some u → |u| ≤ 2 := by
    intro i u hu
    obtain rfl := Option.some.inj hu
    fin_cases i <;> simp [threePoints] <;> norm_num
  have hApproxAll : ∀ i : Fin 3, ControlledApprox (coordinateSetoid (β := β) (some (threePoints i)) Q'
      (stackScaledComap (β := β) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)))
      (StructuralData.smul ((shiftedLevelCount β r : ℝ≥0)⁻¹) (GradedFlag.pushNodeFamily (fun _ : GridParameters Φ β r => Q') (some (threePoints i)) (2 * r : ℝ≥0)
        (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) hApprox)))
      ((((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((shiftedLevelCount β r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 *
        Real.sqrt (Fintype.card (GridParameters Φ β r)))) :=
    fun i => TransferCertificate.ControlledApprox.smul _ (GradedFlag.controlledApprox_pushed (Φ := Φ × Fin (r + 1)) (r := segmentDegree β r) (q' := fun _ => Q')
      (some (threePoints i)) (2 * r : ℝ≥0) hApproxBound)
  have hGraded := TransferCertificate.ControlledApprox.averagedStructuralData threePoints_injective hZeroOnePair (by norm_num : 0 < 3) hToNNRealPos R₀ hApproxAll
  have hQBound : ∀ (_ : Fin 3) (_ : GridParameters Φ β r),
      (3 : ℝ) ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * (Q' : ℝ) * sc.T ^ 10 ≤ Q := by
    intro _ _
    refine le_trans ?_ hScaledQLe
    have hThreePowLeFourPow : (3 : ℝ) ^ segmentDegree β r ≤ 4 ^ segmentDegree β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((segmentDegree β r : ℝ) + 1) * (Q' : ℝ) * sc.T ^ 10 := by positivity
    nlinarith [hThreePowLeFourPow, hp]
  have hGSqLe : sc.G ^ 2 ≤ (R₀ : ℝ) / ((Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) : ℝ≥0) : ℝ) := by
    rw [le_div_iff₀ (NNReal.coe_pos.mpr hToNNRealPos), Real.coe_toNNReal _ hScaledRhoLower]
    linarith
  have hFlag := GradedFlag.interpolated_family_combined (k := 3) hScaled8 threePoints_injective le_rfl (by push_cast; linarith) hZeroOnePair
    ⟨fun i => by fin_cases i <;> simp [threePoints] <;> linarith, by simp <;> linarith, by simp <;> linarith⟩
    (Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r)) hTLeScaledT hScaledTLeG R₀ hR0Bound2 hGPowLeLambda (fun i => some (threePoints i)) hnd
    (fun _ => (shiftedLevelCount β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => hCLogT) (g := fun _ => StepFamilyLift.scaledStepFamily2 h η β r stepFamily)
    (fun _ x => (hApprox x).toBoundedStep) (fun _ x => (hApprox x).le_one) hnm (Q := fun _ _ => Q) (fun _ _ => hLogQLeRoot)
    (fun _ => hApprox) Q' hQBound hq₀ (o := PrimePowerApproximation.lowDigitSum sc 5) (lowDigitSum_five_le hScaled8)
    (fun i => FilteredShiftedMono.filteredShifted_mono_radius (GradedFlag.pushed_family_witt_filtered hScaled8 (some (threePoints i)) (hnd i) (2 * r : ℝ≥0)
      ((shiftedLevelCount β r : ℝ≥0)⁻¹) hCLogT hApprox (fun _ => hq₀) (fun _ => hLogSumLe) hnm) hGSqLe)
    1 (by rw [NNReal.coe_one]; linarith) (a' := fun x => (liftedStepFamily (β := β) h η stepFamily x).toBoundedStep h η)
    (fun x => (J' x).toBoundedStep) (fun x => (J' x).le_one) J' _ (hB hN hRMono hst hle hIndexSumLeK)
  have hfin := controlled_trans hGraded (controlled_of_smul_one hFlag)
  intro X hX
  refine (hfin X hX).trans ?_
  have hInvMul : (((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (shiftedLevelCount β r : ℝ) = 1 := by
    rw [NNReal.coe_inv, NNReal.coe_natCast]
    exact inv_mul_cancel₀ hCountPos.ne'
  have hSqrtNonneg : (0 : ℝ) ≤ Real.sqrt (Fintype.card (GridParameters Φ β r)) := Real.sqrt_nonneg _
  have hs : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.etaPos.le (Real.sqrt_nonneg _)
  have hCB : boxBound ≤ max boxBound 0 := le_max_left _ _
  have hMaxNonneg2 : 0 ≤ max boxBound 0 := le_max_right _ _
  have a0 : (((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((shiftedLevelCount β r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 *
      Real.sqrt (Fintype.card (GridParameters Φ β r))) = PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
    rw [← mul_assoc, ← mul_assoc, hInvMul, one_mul]
  have a1 := mul_le_mul_of_nonneg_right hDigitSumMono hSqrtNonneg
  have a3 := mul_le_mul_of_nonneg_right hCB (mul_nonneg hLowDigit2 hSqrtNonneg)
  have hMulBound := mul_le_mul_of_nonneg_right hCB (mul_nonneg hs hSqrtNonneg)
  have hSMNonneg := mul_nonneg hs hSqrtNonneg
  have hCoeffProdNonneg := mul_nonneg hMaxNonneg2 (mul_nonneg hLowDigit2 hSqrtNonneg)
  have a7 : 0 ≤ (max boxBound 0 + 100) / (scaledHeight2 h * shiftedLevelCount β r) := div_nonneg (by linarith) hScaledRhoLower
  have a2 := mul_nonneg hLowDigit2 hSqrtNonneg
  have hCoeffSMNonneg := mul_nonneg hMaxNonneg2 (mul_nonneg hs hSqrtNonneg)
  have hLowSumMono : PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 7 := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hCoeffSum7Nonneg := mul_nonneg hMaxNonneg2 (hLowDigit2.trans hLowSumMono)
  rw [a0]
  linarith [a1, a2, a3, hMulBound, hSMNonneg, hCoeffProdNonneg, hCoeffSMNonneg, a7, hCoeffSum7Nonneg, h2t, hLowSumMono, hLowDigit2]

end WideScaleApprox

theorem wide_scale_approx : wideScaleApproxClaim := by
  obtain ⟨c, C, hC⟩ := WideScaleApprox.wide_scale_approx_aux
  refine ⟨c, max C 0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc stepFamily Q Q' _ _ R₀ hN hR hst hle hIndexSumLeK hQPos hScaledQLe hQPrimeLe hRegular31 hLogQLe18
    hq₀ hLogQLe5 hR₀ hR0Bound2 J J' X hX
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hR.env.prime_power_scale_of_bounds.1
  have hLowSumMono : PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 7 := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hLowDigit2 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := Real.rpow_nonneg (by linarith) _
  have hScaledRhoLower : 0 ≤ scaledHeight2 h * shiftedLevelCount β r := mul_nonneg (by unfold scaledHeight2; linarith [hN.h_pos]) (Nat.cast_nonneg _)
  refine (hC hN hR hst hle hIndexSumLeK hQPos hScaledQLe ((Real.rpow_le_rpow_of_exponent_le hOneLeT5 (le_max_left _ _)).trans hQPrimeLe) hRegular31 hLogQLe18 hq₀ hLogQLe5 hR₀ hR0Bound2 J J' X hX).trans ?_
  have hM : 0 ≤ Real.sqrt (Fintype.card (GridParameters Φ β r)) := Real.sqrt_nonneg _
  have hs : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.etaPos.le (Real.sqrt_nonneg _)
  have hCLeMax : C ≤ max C 0 := le_max_left _ _
  have hMaxNonneg : 0 ≤ max C 0 := le_max_right _ _
  have hScaledLe : C * PrimePowerApproximation.lowDigitSum sc 5 ≤ max C 0 * PrimePowerApproximation.lowDigitSum sc 7 :=
    (mul_le_mul_of_nonneg_right hCLeMax hLowDigit2).trans (mul_le_mul_of_nonneg_left hLowSumMono hMaxNonneg)
  have hSqrtTermLe : C * η * Real.sqrt (r * Θ) ≤ max C 0 * η * Real.sqrt (r * Θ) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hCLeMax hs
  have hDivLe : C / (scaledHeight2 h * shiftedLevelCount β r) ≤ max C 0 / (scaledHeight2 h * shiftedLevelCount β r) := div_le_div_of_nonneg_right hCLeMax hScaledRhoLower
  have hMaxMulNonneg : 0 ≤ max C 0 * PrimePowerApproximation.lowDigitSum sc 7 := mul_nonneg hMaxNonneg (hLowDigit2.trans hLowSumMono)
  have hSumMul := mul_le_mul_of_nonneg_right (add_le_add hScaledLe hSqrtTermLe) hM
  have hC7Le : C * PrimePowerApproximation.lowDigitSum sc 7 ≤ max C 0 * PrimePowerApproximation.lowDigitSum sc 7 := mul_le_mul_of_nonneg_right hCLeMax (hLowDigit2.trans hLowSumMono)
  linarith

end ZetaTheory.SieveParams
