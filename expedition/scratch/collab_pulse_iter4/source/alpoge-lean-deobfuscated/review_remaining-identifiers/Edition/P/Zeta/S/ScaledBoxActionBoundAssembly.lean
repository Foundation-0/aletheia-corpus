/- Reading edition
Combines action comparisons and approximation scale estimates to bound the reconstructed
expansion pullback with explicit accumulated errors.
-/

module

public import P.Zeta.B.BalancedProjectionsAndPrimeTests
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.F.FinitePeriodShiftsAndReweighting
public import P.Zeta.R.ReweightedExpansionComparison
public import P.Zeta.S.SingleLowerCoordinateShiftControl
public import P.Zeta.R.ReweightedStackApproximation
public import P.Zeta.A.AsymptoticMonotonicityAndCarryTransfer

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.WeightedStepFiberCompatibility.PairedProjectionTests

theorem seven_mul_scale_two_le_scale_three {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) : 7 * PrimePowerApproximation.lowDigitSum sc 2 ≤ PrimePowerApproximation.lowDigitSum sc 3 := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT
  have hSevenPowLeT : (7 : ℝ) ^ (14 : ℕ) ≤ sc.T :=
    ((pow_le_pow_left₀ (by norm_num) (by norm_num : (7 : ℝ) ≤ 10) 14).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT.1
  have h7 : (7 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 27) :=
    calc (7 : ℝ) = ((7 : ℝ) ^ (14 : ℕ)) ^ ((1 : ℝ) / 14) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ ((1 : ℝ) / 14) := Real.rpow_le_rpow (by positivity) hSevenPowLeT (by norm_num)
      _ ≤ sc.T ^ ((2 : ℝ) / 27) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hsplit : PrimePowerApproximation.lowDigitSum sc 2 = PrimePowerApproximation.lowDigitSum sc 3 * (sc.T ^ ((2 : ℝ) / 27))⁻¹ := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_neg hTPos.le, ← Real.rpow_add hTPos]
    norm_num
  have h3 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 3 := Real.rpow_nonneg hTPos.le _
  have hpos : 0 < sc.T ^ ((2 : ℝ) / 27) := Real.rpow_pos_of_pos hTPos _
  rw [hsplit]
  calc 7 * (PrimePowerApproximation.lowDigitSum sc 3 * (sc.T ^ ((2 : ℝ) / 27))⁻¹) = PrimePowerApproximation.lowDigitSum sc 3 * (7 / sc.T ^ ((2 : ℝ) / 27)) := by ring
    _ ≤ PrimePowerApproximation.lowDigitSum sc 3 * 1 := by gcongr; rw [div_le_one hpos]; exact h7
    _ = PrimePowerApproximation.lowDigitSum sc 3 := mul_one _

theorem erase_low_box_add {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : PairDecomposition Pl Rest σ) {Q' q' : σ → ℕ} (b : Box Q') (c : Box q') :
    e.nonLowerPart (liftAdd b c) = liftAdd (e.nonLowerPart b) (e.nonLowerPart c) := by
  funext α
  by_cases h : e.isLower α <;> simp [PairDecomposition.nonLowerPart, liftAdd, h]

theorem le_congr_action {w : ZeroEstimates.Setup2} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : StructuralData w Γ}
    {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ) (he : ∀ b c, act b c = act' b c) : Le act' ξ y δ := by
  have hActEq : act = act' := funext fun b => funext fun c => he b c
  subst hActEq
  exact h

theorem reconstructed_expansion_action_bound {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype Rest] {e : PairDecomposition Pl Rest σ}
    {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)]
    [∀ α, NeZero (e.scaledModuli a Q α)] (ha : e.AdmissibleScale a q) (hCompatible5 : e.AdmissibleScale a Q) (hALeTwo2 : a ≤ 2) (hT : PrimePowerApproximation.isAdmissible2 sc) (hlo : 3 ≤ sc.lo)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (hOneLeHn3 : 1 ≤ Hn)
    (hGapBound4 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (hIndexJ : 4 ≤ J)
    (hQGrowth : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hLogWidthLe : ∀ α, Real.log (e.scaledModuli a Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {t : ℝ≥0} (ht : 1 ≤ t) (baseRadius R' : ℕ) {st st' : σ → ℕ → ℝ → ℝ≥0} (hVanishing12 : ∀ α, w.VanishingWeights sc (Q α) (st α))
    (J' : ∀ α, w.VanishingWeights sc (e.scaledModuli a Q α) (st' α)) (hVanishing : ∀ π, w.VanishingWeights sc (Q (e.lo π)) (st' (e.lo π)))
    (Z : StructuralData w (Box q)) {d e₁ : ℝ}
    (hle : Le liftAdd (averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t baseRadius fun v =>
        comap2 (e.shearMatrix (ν v)) (e.shear_matrix_balanced (ν v)) (StructuralData.stack fun α => (hVanishing12 α).toRationalApproximantFamily.toStructuralData)) Z d)
    (hControlledApprox : ControlledApprox (comap2 (e.ex a wi) (e.ex_balanced hCompatible5 wi)
        (averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t baseRadius fun v =>
          comap2 (e.shearMatrix (ν v)) (e.shear_matrix_balanced (ν v)) (StructuralData.stack fun α => (hVanishing12 α).toRationalApproximantFamily.toStructuralData)))
        (gluedFamily e hCompatible5 (fun α => (J' α).toRationalApproximantFamily.toStructuralData) (fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData)) e₁) :
    Le liftAdd (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData)
      (doubleReweightAndCut 1 e.nonLowerPart e.maskedBox (reweight 1 (e.rescalingCarryClass a wi) (comap2 (e.ex a wi) (e.ex_balanced ha wi) Z)))
      (d + 2 * e₁ + PrimePowerApproximation.lowDigitSum sc 3 * Real.sqrt (Fintype.card σ) + 10 / t) := by
  classical
  rcases isEmpty_or_nonempty σ with hSigmaEmpty | hSigmaAux6
  · have hsub : ∀ M : σ → ℕ, Subsingleton (Box M) := fun M => ⟨fun x y => funext fun α => isEmptyElim α⟩
    refine ⟨fun c => ⟨fun x y _ => @Subsingleton.elim _ (hsub _) x y,
      fun x => ⟨x, @Subsingleton.elim _ (hsub _) _ _⟩⟩, fun A X hAX => ?_⟩
    have hA : (fun o => liftAdd (A o) (X o)) = A := funext fun o => @Subsingleton.elim _ (hsub _) _ _
    rw [hA, dist_self]
    have hd : 0 ≤ d := le_trans dist_nonneg (hle.2 (fun o => e.ex a wi (A o)) (fun o => e.ex a wi (X o))
      (Locality.nondegenerate_comp_equiv hAX ((Equiv.ofBijective _ (ex_bijective e hCompatible5 wi)).prodCongr
        (Equiv.ofBijective _ (ex_bijective e ha wi)))))
    have he : 0 ≤ e₁ := le_trans dist_nonneg (hControlledApprox A ((nondegenerate_pair_iff (E := A) (E' := X)).1 hAX).1)
    have h3 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 3 * Real.sqrt (Fintype.card σ) :=
      mul_nonneg (Real.rpow_nonneg (le_trans (by positivity) hT.1) _) (Real.sqrt_nonneg _)
    have hScalarCondition : (0 : ℝ) ≤ 10 / (t : ℝ) := by positivity
    linarith
  · have hQPointwiseLe : ∀ α, q α ≤ Q α := fun α => by
      have h1 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (le_trans (one_le_pow₀ (by norm_num)) hT.1)
      have : (q α : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) (hQ α)
      exact_mod_cast this
    have hAPos : 0 < a := ha.1
    have h1 := le_reweight_right (le_of_close_left (le_comap_right (le_comap_equiv_left hle
      (Equiv.ofBijective _ (ex_bijective e hCompatible5 wi))) (e.ex_balanced ha wi)) hControlledApprox) 1 (e.rescalingCarryClass a wi)
    have hn2 : ControlledApprox (add (reweight 1 (e.rescalingCarryClass a wi) (topPath : StructuralData w (Box (e.scaledModuli a q))))
        (comap2 (e.ex a wi) (e.ex_balanced ha wi) Z))
        (reweight 1 (e.rescalingCarryClass a wi) (comap2 (e.ex a wi) (e.ex_balanced ha wi) Z)) 0 := by
      intro X _
      simp [add, reweight, topPath, StructuralData.addFamily, zero_box, box_comm]
    have h2 := le_of_close_right (le_add_right2 (reweighted_family_approx_low_digit_sum ha hCompatible5 hALeTwo2 hT hσ hw hwH hOneLeHn3 hGapBound4 hIndexJ hQGrowth hQ hLogQBound4 J' hVanishing)
      (comap2 (e.ex a wi) (e.ex_balanced ha wi) Z)) hn2
    have h4 := CarryActionTransfer.glued_carry_corrected_action_bound ha hCompatible5 hALeTwo2 hT hσ hQ hLogQBound4 hLogWidthLe wi J' hVanishing (le_comp h1 h2)
    have h5 := le_reweight_of_equivariant h4 h4.1 1 e.nonLowerPart e.nonLowerPart (fun u v => liftAdd v u)
      (fun u => (add_box_bijective_left (Q := e.scaledModuli a Q) u).1) (fun b c => by
        rw [SingleLowerShift.erase_low_translate_lo, erase_low_box_add])
    have hCombinedEstimate := le_of_close_left h5
      (reweighted_glued_approx_stack ha hCompatible5 hALeTwo2 hT hlo hσ hw hwH hOneLeHn3 hGapBound4 hIndexJ hQGrowth hQ hLogQBound4 J' hVanishing)
    have hActionEstimate := le_congr_action (act' := liftAdd) (le_comp hCombinedEstimate
      (reweighted_expansion_action_bound ha hCompatible5 hALeTwo2 hT hσ hw hwH hOneLeHn3 hGapBound4 hIndexJ hQGrowth hQ hLogQBound4 J' hVanishing Z))
      (fun b c => reverse_carry_cancels_translation e hAPos (fun π => hQPointwiseLe _) b c)
    have hActionComparison := le_reweight_of_equivariant hActionEstimate (fun c => add_box_bijective_left c) 1 e.maskedBox e.maskedBox (fun u v => liftAdd v u)
      (fun u => (add_box_bijective_left (Q := e.scaledModuli a Q) u).1) (fun b c => initial_part_box_add e b c)
    have hComposedEstimate := le_of_close_left (le_smoothing hActionComparison 1)
      (split_reconstruction_approx_stack ha hCompatible5 hALeTwo2 hT hσ hw hwH hOneLeHn3 hGapBound4 hIndexJ hQGrowth hQ hLogQBound4 J' hVanishing)
    refine le_mono_error2 hComposedEstimate ?_
    have hSqrtCardMulBound := mul_le_mul_of_nonneg_right (seven_mul_scale_two_le_scale_three hT) (Real.sqrt_nonneg (Fintype.card σ : ℝ))
    have hScalarCondition : (0 : ℝ) ≤ 10 / (t : ℝ) := by positivity
    nlinarith

end ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer
