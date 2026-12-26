/- Reading edition
Shows the box sum of the uniformizations of the base variable and a split variable equals
the reduction of the top element at the prime.
-/

module
public import P.AuxiliaryBounds.P.PairedSphereCapFiltrationConstraints
import P.AuxiliaryBounds.R.ReductionOfSignedDigitExpansions
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.SplitUniformization

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : Place2 L}

theorem uniformization_add_eq_reduced_top (S : PairedCapData w sc g c σ₀ Nodes Grid N AlgNumbers C p) (v : C) :
    S.E.residuePartitionElement S.E.Y ⊞₂ S.E.residuePartitionElement (fun o => (S.E.shiftedX v o, S.E.frame4.T₀ o)) = w.restrictValue p (S.B.top w.W) := by
  classical
  have hB := S.hB
  rw [← S.X_eq, ← S.hTZeroEq, ← S.hYEq10] at hB
  obtain ⟨hX, hTPairNondeg, hIndepXTPair⟩ := nondegenerate_pair_iff.1 S.E.frame4.exists_uniform_multiplier_of_lifts
  obtain ⟨hTZeroNondeg, -, hIndepTZeroTOne⟩ := nondegenerate_pair_iff.1 hTPairNondeg
  have hE : Uniform2 (pair2 S.E.frame4.X S.E.frame4.T₀) := nondegenerate_pair_iff.2 ⟨hX, hTZeroNondeg, hIndepXTPair.mono (Locality.factors_through_self _) (Locality.fst_factors_through_pair _ _)⟩
  have hIndepXTZeroTOne : Indep (pair2 S.E.frame4.X S.E.frame4.T₀) S.E.frame4.T₁ := (Indep.box_assoc2 hIndepXTPair hIndepTZeroTOne).1
  have hIndepXTZeroY : Indep (pair2 S.E.frame4.X S.E.frame4.T₀) S.E.Y :=
    hIndepXTZeroTOne.mono (Locality.factors_through_self _) (S.E.frame4.mono36 ())
  obtain ⟨-, hIndepShiftedPairY⟩ := Indep.shearMatrix hE hIndepXTZeroY fun y =>
    Equiv.prodCongr (Equiv.addRight (coordReduce (w.galoisConjugateBasis 1) N (S.E.ul v * lift2 (w.galoisConjugateBasis 1) y))) (Equiv.refl Nodes)
  have hind : Indep S.E.Y (pair2 (S.E.shiftedX v) S.E.frame4.T₀) := hIndepShiftedPairY.symm
  have hPairSpec := (partitionElement_pair_of_indep (W := w.A.res p.1.P) hind).1
  have hc : partitionValue (w.A.res p.1.P) (pair2 S.E.Y (pair2 (S.E.shiftedX v) S.E.frame4.T₀)) =
      partitionValue (w.A.res p.1.P) fun o => (S.E.frame4.X o, S.E.frame4.T₀ o, S.E.Y o) := by
    apply partitionElement_eq_of_refines
    · intro o o' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [pair2, CapData.shiftedX, Setup2.shiftByIntegralVector, Setup2.galoisIntegerLift, h1, h2, h3]
    · intro o o' h
      simp only [pair2, Prod.mk.injEq] at h
      obtain ⟨hY, hShiftedXEq, hT⟩ := h
      simp only [CapData.shiftedX, Setup2.shiftByIntegralVector, Setup2.galoisIntegerLift, shiftByElement, hY] at hShiftedXEq
      simp only [add_left_inj] at hShiftedXEq
      simp only [hShiftedXEq, hT, hY]
  have hr : w.restrictValue p (S.B.top w.W) = partitionValue (w.A.res p.1.P) fun o => (S.E.frame4.X o, S.E.frame4.T₀ o, S.E.Y o) := by
    rw [hB.top]
    exact reduce_partitionElement w.toLocalExpansionData p hB.compare_of_coordinate_dependence
  rw [hr, ← hc, hPairSpec]

end ZeroEstimates.Field.Quantitative2.LowerBound.SplitUniformization
