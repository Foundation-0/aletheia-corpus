/- Reading edition
Shows that translating every member of a modular vector family by the negative integer
lift of a shared coordinate preserves joint nondegeneracy with that coordinate.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.CommonLiftTranslation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nondegenerate_pair_neg_lift_translate (w : Setup2 L) {q q' : ℕ} [NeZero q] [NeZero q'] {κ : Type} [Fintype κ] [DecidableEq κ]
    (X : SampleDomain → ResidueVector w.D q') (inputFamily : κ → SampleDomain → ResidueVector w.D q) (hU : Uniform2 (pair2 X fun o k => inputFamily k o)) :
    Uniform2 (pair2 X fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o) := by
  classical
  let s : ResidueVector w.D q' → ResidueVector w.D q := fun x => coordReduce (w.galoisConjugateBasis 1) q (-lift2 (w.galoisConjugateBasis 1) x)
  let e : ResidueVector w.D q' × (κ → ResidueVector w.D q) ≃ ResidueVector w.D q' × (κ → ResidueVector w.D q) :=
    { toFun := fun p => (p.1, fun k => p.2 k + s p.1)
      invFun := fun p => (p.1, fun k => p.2 k - s p.1)
      left_inv := fun p => Prod.ext rfl (funext fun k => add_sub_cancel_right (p.2 k) (s p.1))
      right_inv := fun p => Prod.ext rfl (funext fun k => sub_add_cancel (p.2 k) (s p.1)) }
  exact Locality.nondegenerate_comp_equiv hU e

end ZetaTheory.RealizationSystem.CommonLiftTranslation
