/- Reading edition
Establishes basic properties of lifting residue vectors to algebraic integers via a
twisted basis, namely coordinate recovery, locality, injectivity, and bounds on house and
maximal coordinate.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.E.EntropyBoundsForConePerturbations

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

variable {q : ℕ} (β : L ≃ₐ[ℚ] L)

theorem repr_integerLift2 (x : ResidueVector w.D q) (j : w.D) : (w.galoisConjugateBasis β).repr (lift2 (w.galoisConjugateBasis β) x) j = ((x j).val : ℤ) := by
  rw [lift2, Module.Basis.repr_sum_self]

theorem loc_galoisIntegerLift {X : SampleDomain → ResidueVector w.D q} (hX : Loc X) : Loc (w.galoisIntegerLift β X) :=
  hX.comp (lift2 (w.galoisConjugateBasis β))

theorem card_copy_sum [NeZero q] : Fintype.card (ResidueVector w.D q) = q ^ Fintype.card w.D := by
  rw [Fintype.card_fun, ZMod.card]

theorem integerLift_injective [NeZero q] : Function.Injective (fun x : ResidueVector w.D q => lift2 (w.galoisConjugateBasis β) x) := by
  intro x y hxy
  funext j
  have h := w.repr_integerLift2 β x j
  rw [show lift2 (w.galoisConjugateBasis β) x = lift2 (w.galoisConjugateBasis β) y from hxy, w.repr_integerLift2 β y j] at h
  exact ZMod.val_injective _ (by exact_mod_cast h.symm)

theorem house_integerLift_le [NeZero q] (x : ResidueVector w.D q) :
    NumberField.house ((lift2 (w.galoisConjugateBasis β) x : 𝓞 L) : L) ≤ w.supportedSet * Fintype.card w.D * q := by
  have hc : 0 ≤ w.supportedSet := by linarith [w.reduction8.hundred]
  have hj : ∀ j, (|(w.galoisConjugateBasis β).repr (lift2 (w.galoisConjugateBasis β) x) j| : ℝ) ≤ q := by
    intro j
    rw [w.repr_integerLift2 β x j, Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast (ZMod.val_lt (x j)).le
  calc NumberField.house ((lift2 (w.galoisConjugateBasis β) x : 𝓞 L) : L)
      ≤ w.supportedSet * ∑ j, (|(w.galoisConjugateBasis β).repr (lift2 (w.galoisConjugateBasis β) x) j| : ℝ) := (w.reduction8.house β _).2
    _ ≤ w.supportedSet * ∑ _j : w.D, (q : ℝ) := by gcongr with j _; exact hj j
    _ = w.supportedSet * Fintype.card w.D * q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem maxCoordAbs_integerLift_le [NeZero q] (x : ResidueVector w.D q) : maxCoordAbs (w.galoisConjugateBasis β) (lift2 (w.galoisConjugateBasis β) x) ≤ q := by
  refine Finset.sup_le fun j _ => ?_
  rw [w.repr_integerLift2 β x j, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

end Setup2

end ZeroEstimates.Field.Quantitative2
