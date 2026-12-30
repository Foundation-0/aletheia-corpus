import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.Statement

open scoped ENNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.LengthLaws₂
open AbcFoundations AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace LenModInf
variable {T : Closed}

theorem rel_inf_right_le (X Y Y' : T.Sub Unit) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.rel_triangle X (X ⊓ Y') _).trans ?_
  rw [T.rel_inf, add_comm]
  exact add_le_add (T.rel_inf_le X Y Y') le_rfl

theorem relLength_inf_le_of_modular {S S' B W : T.Sub Unit} (le : S ⊔ S' ≤ B) (hB : T.rel B W ≠ ∞)
    (hinf : T.rel (S ⊓ S') W ≠ ∞) (modular : T.rel B W + T.rel (S ⊓ S') W = T.rel S W + T.rel S' W) :
    T.rel ((S ⊔ W) ⊓ (S' ⊔ W)) ((S ⊓ S') ⊔ W) ≤ T.rel B (S ⊔ S') := by
  have key := T.rel_modular (le_sup_right : W ≤ S ⊔ W) (le_sup_right : W ≤ S' ⊔ W)
  rw [sup_idem, inf_idem, T.rel_sup_left, T.rel_sup_left, ← sup_sup_distrib_right, T.rel_sup_left,
    T.rel_add (le_sup_right : W ≤ (S ⊓ S') ⊔ W)
      (le_inf (sup_le_sup_right inf_le_left W) (sup_le_sup_right inf_le_right W)),
    T.rel_sup_left, ← modular, ← add_assoc, ENNReal.add_left_inj hinf] at key
  have fin : T.rel (S ⊔ S') W ≠ ∞ := ne_top_of_le_ne_top hB (T.rel_mono_left le W)
  have tri := T.rel_triangle B (S ⊔ S') W
  rw [key, add_comm] at tri
  exact (ENNReal.add_le_add_iff_right fin).1 tri

end LenModInf

open LenModInf in
theorem lenModInf (hb : BarInf) (h : SupDefSummable) : LenModInf := by
  intro A ℓ a U U' V ha hU hU'
  have scalar := fun S => A.B.rel_scalar ℓ a S ha
  have nonneg : ∀ S : A.M.Sub Unit, 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * FiniteLengthSystem.lg S :=
    fun S => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (FiniteLengthSystem.length_nonneg₃ S)
  have modular : (A.B.pl ℓ).T.rel (A.B.bar ℓ (U ⊔ U')) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.bar ℓ U ⊓ A.B.bar ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) =
      (A.B.pl ℓ).T.rel (A.B.bar ℓ U) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.bar ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) := by
    rw [← hb A ℓ U U', scalar, scalar, scalar, scalar, ← ENNReal.ofReal_add (nonneg _) (nonneg _),
      ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, ← mul_add, FiniteLengthSystem.length_modular₂]
  have finW : ∀ S : A.M.Sub Unit, ∀ Y, (A.B.pl ℓ).T.rel (A.B.bar ℓ S)
      (Y ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ≠ ∞ := fun S Y =>
    ne_top_of_le_ne_top (by rw [scalar]; exact ENNReal.ofReal_ne_top) ((A.B.pl ℓ).T.rel_anti_right _ le_sup_right)
  have bound := (((A.B.pl ℓ).T.rel_triangle (A.B.bar ℓ V)
      ((A.B.bar ℓ U ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ⊓
        (A.B.bar ℓ U' ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o)) _).trans
    (add_le_add (rel_inf_right_le _ _ _) (relLength_inf_le_of_modular ((A.B.bar ℓ).monotone.le_map_sup U U')
      (by rw [scalar]; exact ENNReal.ofReal_ne_top)
      (by rw [← hb A ℓ U U', scalar]; exact ENNReal.ofReal_ne_top) modular)))
  rw [← hb A ℓ U U'] at bound
  unfold ArithOver.lenMod ArithOver.supDef
  rw [← ENNReal.toReal_add (finW _ _) (finW _ _), ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨finW _ _, finW _ _⟩)
    ((h A U U' hU hU').1 ℓ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨finW _ _, finW _ _⟩, (h A U U' hU hU').1 ℓ⟩)
    bound

end AbcNumberFields.DegreeFree.Laws.LengthLaws₂
