/- Reading edition
Shows that the difference of residue lifts of two jointly nondegenerate random vectors is
independent of the first when the prime divides the second modulus.
-/

module
public import P.AuxiliaryBounds.S.SphereCapRectangleAndRowUpdates
public import P.ZeroEstimates.I.IntegerLiftResidueFibers

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.ResidueIndependence
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residue_lift_sub_indep (w : Setup2 L) (p : Place2 L) {q q' : ℕ} [NeZero q] [NeZero q'] {X : SampleDomain → ResidueVector w.D q}
    {Y : SampleDomain → ResidueVector w.D q'} (hXY : Uniform2 (pair2 X Y)) (hP : underlyingPrime p ∣ q') :
    Indep (fun o => residueLiftMap p X o - residueLiftMap p Y o) X := by
  obtain ⟨R, _, e, he⟩ := ZeroEstimates.Field.IntegerLiftResidues.exists_equiv_quotient_prod (w.galoisConjugateBasis 1) p.1.ι hP
  obtain ⟨_, hY, hXYJoint⟩ := nondegenerate_pair_iff.1 hXY
  classical
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  have hNondegenerateCompY : Uniform2 fun o => e (Y o) := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hY e
  obtain ⟨hC, -, -⟩ := nondegenerate_pair_iff.1 (show Uniform2 (pair2 (fun o => (e (Y o)).1) fun o => (e (Y o)).2) from hNondegenerateCompY)
  have hCX : Indep (fun o => (e (Y o)).1) X :=
    hXYJoint.symm.mono (fun ω ω' h => by simp only [h]) (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self X)
  have hS := (Indep.shearMatrix hC hCX fun x =>
    Equiv.subLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι) (lift2 (w.galoisConjugateBasis 1) x))).2
  refine hS.mono (fun ω ω' h => ?_) (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self X)
  simp only [Equiv.subLeft_apply, he] at h
  have key : ∀ o, residueLiftMap p X o - residueLiftMap p Y o = RingHom.kerLift p.1.ι
      (Ideal.Quotient.mk (RingHom.ker p.1.ι) (lift2 (w.galoisConjugateBasis 1) (X o)) -
        Ideal.Quotient.mk (RingHom.ker p.1.ι) (lift2 (w.galoisConjugateBasis 1) (Y o))) := by
    intro o
    simp only [map_sub, RingHom.kerLift_mk, residueLiftMap, Setup2.galoisIntegerLift]
  rw [key ω, key ω', h]

end ZeroEstimates.Field.Quantitative2.LowerBound.ResidueIndependence
