/- Reading edition
Assuming band approximants exist, proves for large x and nondegenerate inputs that a
pairing over the refined setup is at least a scaled entropy budget minus an x⁻⁸ error.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.ZeroEstimates.F.FirstMomentsOfMixedBoxSums
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.Auxiliary.P.PlaceLubMapAndBusemannFunctions
public import P.ZeroEstimates.C.CenteredBusemannDefectBounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.ZeroDensityPairing

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pairing_lower_bound_main (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ v : R.supp → Fin Support2.I → ZeroDensityData2.WeightProfile L, (∀ p b, (R.L' p).admissibleWeight Support2.exponentBound (Support2.scaledWeightPerPrime p.1) (v p b)) →
    ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
      ∀ p ∈ R.attachedSuppAtQ, Support2.twiceSquareScale * R.entropyBudget2 - Support2.twiceSquareScale * Support2.x ^ (-8 : ℝ) ≤
        (R.chain2 p.1).b (R.coordinatePartition X blockPoints) ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun bound5 _ windowProfileFamily2 upperExponent c B => ⟨1, fun Support2 R hx v _ X blockPoints hU p _ => ?_⟩⟩
  haveI := Support2.qNeZero
  have hZPos : (0 : ℝ) < R.Z := by linarith [R.hundred_le]
  have hh : 0 < Support2.h := lt_of_lt_of_le (by positivity) R.hZPowLeH
  have hx0 : 0 < Support2.x := by linarith
  have ht : 0 ≤ Support2.twiceSquareScale := by unfold ZeroDensityData.twiceSquareScale ZeroDensityData.a₀; positivity
  let e : (R.ComponentIndex2 → ResidueVector Support2.w.D Support2.q) × (Fin Support2.I → ResidueVector Support2.w.D R.q') ≃
      (R.ComponentIndex2 → ResidueVector Support2.w.D Support2.q) × (Fin Support2.I → ResidueVector Support2.w.D R.q') :=
    { toFun := fun z => (fun k => z.1 k + coordReduce (Support2.w.galoisConjugateBasis 1) Support2.q (-lift2 (Support2.w.galoisConjugateBasis 1) (z.2 (R.pieceBlock k))), z.2)
      invFun := fun z => (fun k => z.1 k - coordReduce (Support2.w.galoisConjugateBasis 1) Support2.q (-lift2 (Support2.w.galoisConjugateBasis 1) (z.2 (R.pieceBlock k))), z.2)
      left_inv := fun z => Prod.ext (funext fun k => add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (funext fun k => sub_add_cancel _ _) rfl }
  have hU' : Uniform2 fun o => ((fun k => X k o), fun b => blockPoints b o) := hU
  have hPairNondegenerate : Uniform2 (pair2 (fun o k => R.transvectedInputs X blockPoints k o) (fun o b => blockPoints b o)) := nondegenerate_comp_equiv hU' e
  have hFstNondegenerate : Uniform2 (fun o k => R.transvectedInputs X blockPoints k o) := nondegenerate_fst_of_pair hPairNondegenerate
  have hL2 : Loc (fun o => ((fun b => coordReduce (Support2.w.galoisConjugateBasis 1) (Q ^ R.r') (Support2.w.galoisIntegerLift 1 (blockPoints b) o)),
      fun k => R.transvectedInputs X blockPoints k o)) := by
    obtain ⟨I, hI⟩ := hU'.1
    refine ⟨I, fun ω ω' hω => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hI hω)
    have hX : ∀ k, X k ω = X k ω' := fun k => congrFun h1 k
    have hCoordEq : ∀ b, blockPoints b ω = blockPoints b ω' := fun b => congrFun h2 b
    simp only [RefinedSetup.transvectedInputs, ZeroEstimates.Field.Quantitative2.Setup2.shiftByIntegralVector, ZeroEstimates.Field.Quantitative2.Setup2.galoisIntegerLift, hX, hCoordEq]
  have hFirstMomentZero : (R.coordinatePartition X blockPoints).mean2 = 0 := (polar_partitionElement hFstNondegenerate.1).mean2
  have hSmulFirstMomentZero : (Support2.twiceSquareScale.toNNReal • R.jointCoordinatePartition X blockPoints).mean2 = 0 := by
    rw [Filtration2.degree_smul]
    unfold RefinedSetup.jointCoordinatePartition
    rw [(polar_partitionElement hL2).mean2, mul_zero]
  have hb := ((R.chain2 p.1).stageFactor.inner_le_busemann (R.coordinatePartition X blockPoints) (Support2.twiceSquareScale.toNNReal • R.jointCoordinatePartition X blockPoints)).1
  have hip : pairing2 (R.coordinatePartition X blockPoints) (R.jointCoordinatePartition X blockPoints) = R.entropyBudget2 := by
    rw [inner_comm]
    unfold RefinedSetup.jointCoordinatePartition RefinedSetup.coordinatePartition
    rw [gram_partitionElement_of_coarser hL2 (snd_factors_through_pair (fun o b => coordReduce (Support2.w.galoisConjugateBasis 1) (Q ^ R.r') (Support2.w.galoisIntegerLift 1 (blockPoints b) o))
      (fun o k => R.transvectedInputs X blockPoints k o)), entropy_eq_log_card_of_uniform hFstNondegenerate]
    unfold RefinedSetup.entropyBudget2
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  rw [ZeroEstimates.centered_of_first_moment_zero hFirstMomentZero, ZeroEstimates.centered_of_first_moment_zero hSmulFirstMomentZero, inner_smul_right2, hip, Real.coe_toNNReal _ ht] at hb
  have hMulNegPowNonneg : 0 ≤ Support2.twiceSquareScale * Support2.x ^ (-8 : ℝ) := mul_nonneg ht (Real.rpow_nonneg hx0.le _)
  show Support2.twiceSquareScale * R.entropyBudget2 - Support2.twiceSquareScale * Support2.x ^ (-8 : ℝ) ≤
    (R.chain2 p.1).stageFactor.b (R.coordinatePartition X blockPoints) ((R.chain2 p.1).stageFactor.nu2 (Support2.twiceSquareScale.toNNReal • R.jointCoordinatePartition X blockPoints))
  linarith

end ZetaTheory.ZeroDensityPairing
