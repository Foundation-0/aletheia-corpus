import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.Statement

open scoped ENNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.LengthLaws₂
open AbcFoundations AbcNumberFields.DegreeFree

namespace LenModLower

private theorem rel_eq_rel_sup_add {T : Closed} {B S' : T.Sub Unit} (le : S' ≤ B) (W : T.Sub Unit) :
    T.rel B W = T.rel B (S' ⊔ W) + T.rel S' W := by
  rw [← T.rel_sup_left B, T.rel_add (le_sup_right : W ≤ S' ⊔ W) (sup_le_sup_right le _), T.rel_sup_left, sup_comm B,
    T.rel_sup_of_le le_sup_right]

private theorem ofReal_le {T : Closed} {B S S' W : T.Sub Unit} (le : S' ≤ B) {c x y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hB : T.rel B W = ENNReal.ofReal (c * x)) (hS' : T.rel S' W = ENNReal.ofReal (c * y)) :
    ENNReal.ofReal (c * (x - y)) ≤ T.rel S (S' ⊔ W) + T.rel B (S ⊔ S') := by
  have split := rel_eq_rel_sup_add le W
  rw [hB, hS'] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hc hy), split, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (S' ⊔ W) = 0 := T.rel_of_le le_sup_left
  simpa only [zero, add_zero] using WindowLength.rel_le_add_defect B S S' (S' ⊔ W)

end LenModLower

open LenModLower in
theorem lenModLower (h : SupDefSummable) : LenModLower := by
  intro A ℓ a U U' ha hU hU'
  set T := (A.B.pl ℓ).T
  set W := A.B.op ℓ (Matrix.of fun _ _ : Unit => a) T.o
  set c : ℝ := (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F
  have hc : 0 ≤ c := by positivity
  have le : A.B.bar ℓ U' ≤ A.B.bar ℓ (U ⊔ U') := (A.B.bar ℓ).monotone le_sup_right
  have leS : A.B.bar ℓ U ≤ A.B.bar ℓ (U ⊔ U') := (A.B.bar ℓ).monotone le_sup_left
  have key := ofReal_le (S := A.B.bar ℓ U) le hc (FiniteLengthSystem.length_nonneg₃ U') (A.B.rel_scalar ℓ a (U ⊔ U') ha)
    (A.B.rel_scalar ℓ a U' ha)
  have supFin : T.rel (A.B.bar ℓ (U ⊔ U')) (A.B.bar ℓ U ⊔ A.B.bar ℓ U') ≠ ∞ := (h A U U' hU hU').1 ℓ
  have lenFin : T.rel (A.B.bar ℓ U) (A.B.bar ℓ U' ⊔ W) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((T.rel_mono_left leS _).trans (T.rel_anti_right _ le_sup_right))
    exact (A.B.rel_scalar ℓ a (U ⊔ U') ha).trans_ne ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨lenFin, supFin⟩),
    ENNReal.toReal_add lenFin supFin] at key
  rw [ValLat.rel_eq_sup, FiniteLengthSystem.val_eq_length, FiniteLengthSystem.val_eq_length]
  exact key

end AbcNumberFields.DegreeFree.Laws.LengthLaws₂
