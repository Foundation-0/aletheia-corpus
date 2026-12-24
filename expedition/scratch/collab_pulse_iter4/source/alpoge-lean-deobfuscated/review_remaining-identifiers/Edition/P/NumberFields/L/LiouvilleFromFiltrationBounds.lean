/- Reading edition
Combines bounds on lattice relative values, centered indicator norms, scaled coefficients
and accumulated errors with earlier reductions to establish the Liouville conclusion.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

private theorem rel_mem_unit_interval2 (A : LocalExpansionData) (S T : A.M.Sub Unit) :
    0 ≤ ValuedLattice.rel S T ∧ ValuedLattice.rel S T ≤ 1 := by
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
  refine ⟨sub_nonneg.2 (ValuedLattice.strict.monotone inf_le_left), ?_⟩
  exact (sub_le_self _ (Filtration2.val_nonneg _)).trans ((Filtration2.val_le_total _).trans_eq hm)

private theorem norm_centered_bool_indicator_le_one (A : LocalExpansionData) (T : A.M.Sub Unit) : norm2 (Filtration2.indicator2 T).centerByFirstMoment ≤ 1 := by
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
  have h₁ := Filtration2.norm_centerByFirstMoment_le hm (Filtration2.indicator2 T)
  have h₂ : norm2 (Filtration2.indicator2 T) ^ 2 ≤ 1 :=
    (Filtration2.norm_indicator_sq T).trans_le ((Filtration2.val_le_total T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (normOf_nonneg _)).1 h₂)

private theorem error_sum_le_inv_log_pow_two_mul_J {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (hK : K.Admissible6) :
    4 + 2 * (K.invLogPow 3 * K.J) + 2 * (K.invLogPow 10 * K.J) + K.invLogPow 10 * K.J +
      K.J * (2 * K.invLogPow 60 + 1 + 2 * K.invLogPow 10) + 2 * K.invLogPow 4 * K.J ≤ K.invLogPow 2 * K.J := by
  have hKBound := hK.eventually_one_le_J
  have hScaleSixty := hK.one_le_invLogPow (i := 60) (by norm_num)
  have a₁ := hK.hundred_mul_invLogPow_le (i := 2) (j := 3) (by norm_num)
  have a₂ := hK.hundred_mul_invLogPow_le (i := 3) (j := 4) (by norm_num)
  have a₃ := hK.hundred_mul_invLogPow_le (i := 4) (j := 10) (by norm_num)
  have a₄ := hK.hundred_mul_invLogPow_le (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.invLogPow 3 + 2 * K.invLogPow 4 + 5 * K.invLogPow 10 + 7 * K.invLogPow 60 ≤ K.invLogPow 2 := by
    linarith [hK.errorBound_pos 60]
  have hJ' := mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hKBound)
  have hScaleDiffMulNonneg := mul_nonneg (sub_nonneg.2 hScaleSixty) (zero_le_one.trans hKBound)
  nlinarith

private theorem coefficient_bound_two_of_one {A : LocalExpansionData} {n : ℕ} {ι : Type} {K : ValueContext A n} {q : Nat.Primes} {SubmodulesInCoordinateSpan : ι → ℕ}
    {z : ι → K.C → ℤ} (hz : HasScaledCoefficientBound K q SubmodulesInCoordinateSpan 1 z) : HasScaledCoefficientBound K q SubmodulesInCoordinateSpan 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem liouville_reduction : LiouvilleReduction := by
  intro initialInput firstConsequence hStageInput stepConsequence hStageReduction secondConsequence auxConsequence jointConclusion upperBoundConsequence corner
    A n ι _ _ K dep τ a hK hS V z ω γ x x' hz hCountSlice hω hOmegaMem2 hx hx' hAtomCount2 hNonvanishing hCut3
  obtain ⟨p, hPValid, hRayBound, hHeightBound⟩ := hCountSlice
  have hJNonneg : 0 ≤ K.J := hK.j_pos.le
  set ω' : SignedDigitExpansion dep → ℝ≥0 := fun β => ω (G.SignedDigitExpansion.slot β)
  obtain ⟨y', hCornerWitness, hsub⟩ := corner a hK hS V ω' (fun β => hω _)
  have hXSizeLeQ : atomCount x ≤ K.Q := le_trans (Nat.le_add_right _ _) hAtomCount2
  have hXAltSizeLeQ : atomCount x' ≤ K.Q := le_trans (Nat.le_add_left _ _) hAtomCount2
  have hJointX := (jointConclusion a hK hS V x hx hXSizeLeQ).1
  have hJointXAlt := (jointConclusion a hK hS V x' hx' hXAltSizeLeQ).1
  have hrep := (V.rep 0 ω' (fun β => ⟨by simp, hω _⟩)).2.1
  have hFirstBound := firstConsequence K hK a.F (K.indexedBlockRow (IsPlaneNorm dep))
  have hRepBound := hFirstBound.mono _ _ _ (K.invLogPow 50) _ 10 _ (K.Q ^ 10) hrep (hK.errorBound_antitone (by norm_num))
    (by norm_num) (hK.one_le_Q_pow 10)
  have hRayRep := hRayBound _ hRepBound
  have hConstrainedLower : ∀ T, A.constrainedValue a.q a.Λ T + K.J * pairing2 (Filtration2.indicator2 T).centerByFirstMoment (V.x 0 ω').centerByFirstMoment - K.invLogPow 10 * K.J ≤
      A.constrainedValue a.q p T := by
    intro T
    have hΛ := K.S.additionLawsExistIff.twist.ind a.q a.Λ T 1 a.volume3
    have hp := K.S.additionLawsExistIff.twist.ind a.q p T 1 hPValid
    simp only [LocalExpansionData.localFiltrationValue, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hb := hRayRep.2 (Filtration2.indicator2 T)
    have hn := mul_le_mul_of_nonneg_left (norm_centered_bool_indicator_le_one A T)
      (mul_nonneg (hK.errorBound_pos 10).le hJNonneg)
    linarith
  have heU : ∀ T, T = x.eval V.val ⊔ x'.eval V.val ∨ T = x.eval V.val ⊓ x'.eval V.val →
      A.constrainedValue a.q p T ≤ K.J * pairing2 (Filtration2.indicator2 T).centerByFirstMoment (V.x 0 ω').centerByFirstMoment + K.invLogPow 3 * K.J := by
    rintro T (rfl | rfl)
    · exact upperBoundConsequence a hK hS V ω p (x ⊔ x') hω hPValid hRayBound ⟨hx, hx'⟩ hAtomCount2
    · exact upperBoundConsequence a hK hS V ω p (x ⊓ x') hω hPValid hRayBound ⟨hx, hx'⟩ hAtomCount2
  have hHeightAtZ := hHeightBound z hz hOmegaMem2
  have hgx : dist (a.mv z • V.x 0 ω') (V.x 0 ω') ≤ 2 * K.invLogPow 60 + 1 := by
    obtain ⟨stageWitness, -, -, hStageCond, -⟩ := (hStageInput K).2 dep z 0
    rw [zero_add, stageWitness] at hStageCond
    have hoff : IsAdapted (renameFamily2 (a.mv z) a.F) (map_mem2 (pairedCoordinateShear K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact a.hAdapted9 z (coefficient_bound_two_of_one hz)
    have h₁ := hFirstBound.carry a.F (pairedCoordinateShear K dep z) (shearedCoordinateRows K dep z) (a.mv z) _ _ _ 99 1 1 a.hCoordFamily.1 hoff
      hStageCond hrep
    have h₃ : K.WittRepresentable a.F (K.indexedBlockRow (IsPlaneNorm dep)) (G.wt dep 0 ω') (a.mv z • V.x 0 ω') (K.invLogPow 60) 99 1 := by
      have := stepConsequence K hK a.F z 0 0 ω' 1 _ _ 99 1 (fun β => Or.inl (by simp))
        (by rwa [one_smul])
      rwa [one_smul, stageWitness] at this
    have hReductionAtTen := ((hStageReduction K hK).2 a.F a.finiteBlockFiltration a.hCoordFamily
      (initialInput K dep τ hK hS).card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hc : 1 + 1 ≤ K.Q ^ 59 := by
      have hScaleZeroLe := hK.hundred_mul_pow_le_pow_nat (i := 0) (j := 59) (by norm_num)
      rw [pow_zero, mul_one] at hScaleZeroLe
      omega
    have hd := secondConsequence K hK a.F _ _ _ _ _ _ _ 99 100 1 1 hReductionAtTen h₃ hrep (by norm_num) (by norm_num) hc
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have hStepProperty := (V.joinShiftedUnit 0 ω' γ).2
  have hMeetLeEvalAlt : (x.eval V.val ⊔ x'.eval V.val) ⊓
      (V.x 0 ω').step ((V.level2 0 ω' γ : ℤ) : ℝ) ≤ x'.eval V.val := by
    have e : V.val ⟨0, 0, ω', γ⟩ = (V.x 0 ω').step ((V.level2 0 ω' γ : ℤ) : ℝ) := by
      simp only [LocalGeodesicModel.WeightedFiltrationData.val, a.actOn_zero]
      exact A.act2.one Unit _
    rw [← e]
    exact hCut3
  have hIB := auxConsequence K.S.c₀ K.J ((V.level2 0 ω' γ : ℤ) : ℝ) (K.invLogPow 3 * K.J) (K.invLogPow 10 * K.J)
    (K.invLogPow 10 * K.J) a.q a.Λ p (a.mv z) (V.x 0 ω') y' (x.eval V.val) (x'.eval V.val)
    K.S.additionLawsExistIff.twist hJointX hJointXAlt hPValid hJNonneg hMeetLeEvalAlt (hsub _ hNonvanishing) heU hConstrainedLower hHeightAtZ
  obtain ⟨hr0, hr1⟩ := rel_mem_unit_interval2 A (x.eval V.val) (x'.eval V.val)
  have hZeroValueEq : a.latticeValue 0 (x'.eval V.val) = A.constrainedValue a.q a.Λ (x'.eval V.val) := by
    simp [LocalGeodesicModel.latticeValue, a.actOn_zero]
  have hMovedValueEq : a.latticeValue z (x.eval V.val) = A.constrainedValue a.q (a.mv z • a.Λ) (x.eval V.val) := rfl
  have hA : K.J * ((V.level2 0 ω' γ : ℤ) : ℝ) * ValuedLattice.rel (x.eval V.val) (x'.eval V.val) ≤
      γ * K.sig * K.J * ValuedLattice.rel (x.eval V.val) (x'.eval V.val) + 2 * K.invLogPow 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hStepProperty hJNonneg) hr0
    have h₂ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (hK.errorBound_pos 4).le) hJNonneg) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgx (mul_le_mul_of_nonneg_left hCornerWitness (by norm_num : (0 : ℝ) ≤ 2))) hJNonneg
  have hE := error_sum_le_inv_log_pow_two_mul_J hK
  rw [hZeroValueEq, hMovedValueEq]
  linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
