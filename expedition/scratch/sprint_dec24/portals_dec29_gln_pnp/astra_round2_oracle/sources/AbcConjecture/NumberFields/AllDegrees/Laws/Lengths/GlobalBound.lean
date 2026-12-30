import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.Statement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.LengthLaws₂
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcNumberFields.DegreeFree.Laws

namespace BoundFromParts

theorem weight_nonneg {F : Type} [Field F] [NumberField F] (ℓ : Nat.Primes) (a : 𝓞 F) :
    0 ≤ Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) :=
  mul_nonneg (Real.log_natCast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end BoundFromParts

open BoundFromParts in
theorem boundFromParts : BoundFromParts := by
  intro le valuations A q a U U' ha
  have hsum := (valuations A.F q a ha).1
  have hrel : 0 ≤ ValLat.rel U U' := ValLat.rel_nonneg U U'
  refine ⟨?_, ?_⟩
  · unfold ArithOver.lenOff
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [hsum, Finset.sum_mul]
    unfold ArithOver.lenOff
    calc _ ≤ ∑ ℓ ∈ (Heights.Setup.supp (Algebra.norm ℤ a).natAbs).erase q,
            Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F) * ValLat.rel U U' := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le A ℓ a U U' ha) (Real.log_natCast_nonneg _)
      _ ≤ _ := by
          convert Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q _)
            (fun ℓ _ _ => mul_nonneg (weight_nonneg ℓ a) hrel)

end AbcNumberFields.DegreeFree.Laws.LengthLaws₂
