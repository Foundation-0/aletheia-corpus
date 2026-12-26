/- Reading edition
Shows that combining the arithmetic uniformizations of one coordinate and a shifted pair
recovers the reduced top filtration of the digit expansion.
-/

module
public import P.ZeroEstimates.P.PairedSphereCapConditions
import P.ZeroEstimates.R.ReductionOfOppositeFiltrations
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.SplitUniformization

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : Place2 L}

theorem uniformization_add_eq_reduced_top (S : PairedCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C p) (v : C) :
    S.E.stepFiber S.E.Y ⊞₂ S.E.stepFiber (fun o => (S.E.shiftedX v o, S.E.transfer16.T₀ o)) = w.restrictValue p (S.B.top w.W) := by
  classical
  have hB := S.hB
  rw [← S.X_eq, ← S.degree_eq, ← S.dataEq] at hB
  obtain ⟨hX, hTPairNondeg, hIndepXTPair⟩ := nondegenerate_pair_iff.1 S.E.transfer16.exists_uniform_multiplier_of_lifts
  obtain ⟨hTZeroNondeg, -, hIndepTZeroTOne⟩ := nondegenerate_pair_iff.1 hTPairNondeg
  have hE : Uniform2 (pair2 S.E.transfer16.X S.E.transfer16.T₀) := nondegenerate_pair_iff.2 ⟨hX, hTZeroNondeg, hIndepXTPair.mono (Locality.factors_through_self _) (Locality.fst_factors_through_pair _ _)⟩
  have hIndepXTZeroTOne : Indep (pair2 S.E.transfer16.X S.E.transfer16.T₀) S.E.transfer16.T₁ := (Indep.box_assoc2 hIndepXTPair hIndepTZeroTOne).1
  have hIndepXTZeroY : Indep (pair2 S.E.transfer16.X S.E.transfer16.T₀) S.E.Y :=
    hIndepXTZeroTOne.mono (Locality.factors_through_self _) (S.E.transfer16.factorsThrough ())
  obtain ⟨-, hIndepShiftedPairY⟩ := Indep.shearMatrix hE hIndepXTZeroY fun y =>
    Equiv.prodCongr (Equiv.addRight (coordReduce (w.galoisConjugateBasis 1) N (S.E.ul v * lift2 (w.galoisConjugateBasis 1) y))) (Equiv.refl bound12)
  have hind : Indep S.E.Y (pair2 (S.E.shiftedX v) S.E.transfer16.T₀) := hIndepShiftedPairY.symm
  have hPairSpec := (partitionElement_pair_of_indep (W := w.A.res p.1.P) hind).1
  have hc : partitionValue (w.A.res p.1.P) (pair2 S.E.Y (pair2 (S.E.shiftedX v) S.E.transfer16.T₀)) =
      partitionValue (w.A.res p.1.P) fun o => (S.E.transfer16.X o, S.E.transfer16.T₀ o, S.E.Y o) := by
    apply partitionElement_eq_of_refines
    · intro o o' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [pair2, SphereCapData.shiftedX, Setup2.shiftByIntegralVector, Setup2.galoisIntegerLift, h1, h2, h3]
    · intro o o' h
      simp only [pair2, Prod.mk.injEq] at h
      obtain ⟨hY, hShiftedXEq, hT⟩ := h
      simp only [SphereCapData.shiftedX, Setup2.shiftByIntegralVector, Setup2.galoisIntegerLift, shiftByElement, hY] at hShiftedXEq
      simp only [add_left_inj] at hShiftedXEq
      simp only [hShiftedXEq, hT, hY]
  have hr : w.restrictValue p (S.B.top w.W) = partitionValue (w.A.res p.1.P) fun o => (S.E.transfer16.X o, S.E.transfer16.T₀ o, S.E.Y o) := by
    rw [hB.top]
    exact reduce_partitionElement w.toLocalExpansionData p hB.compare_of_coordinate_dependence
  rw [hr, ← hc, hPairSpec]

end ZeroEstimates.Field.Quantitative2.LowerBound.SplitUniformization
