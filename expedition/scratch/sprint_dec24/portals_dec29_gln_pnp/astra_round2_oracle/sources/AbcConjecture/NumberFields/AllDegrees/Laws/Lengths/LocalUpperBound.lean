import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.Statement

open scoped ENNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.LengthLaws₂
open AbcFoundations

namespace LenModLe

theorem rel_eq_rel_sup_add {T : Closed} {ι : Type} [Fintype ι] {X Y : T.Sub ι} (le : Y ≤ X) (W : T.Sub ι) :
    T.rel X W = T.rel X (Y ⊔ W) + T.rel Y W := by
  rw [← T.rel_sup_left X W, T.rel_add (le_sup_right : W ≤ Y ⊔ W) (sup_le_sup_right le W), T.rel_sup_left Y W,
    sup_comm X W, T.rel_sup_of_le (le_sup_right : W ≤ Y ⊔ W) X]

end LenModLe

theorem lenModLe : LenModLe := by
  intro A ℓ a U U' ha
  have hY : A.B.bar ℓ (U ⊓ U') ≤ A.B.bar ℓ U := (A.B.bar ℓ).mono inf_le_left
  have hY' : A.B.bar ℓ (U ⊓ U') ≤ A.B.bar ℓ U' := (A.B.bar ℓ).mono inf_le_right
  have split := LenModLe.rel_eq_rel_sup_add hY (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.pl ℓ).T.o)
  rw [A.B.rel_scalar ℓ a U ha, A.B.rel_scalar ℓ a _ ha] at split
  have finite : (A.pl ℓ).T.rel (A.B.bar ℓ U)
      (A.B.bar ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.pl ℓ).T.o) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (split ▸ le_self_add)
  have nonneg : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have real := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg nonneg (FiniteLengthSystem.length_nonneg₃ _)),
    ENNReal.toReal_ofReal (mul_nonneg nonneg (FiniteLengthSystem.length_nonneg₃ _))] at real
  calc A.B.lenMod ℓ a U U'
      ≤ ((A.pl ℓ).T.rel (A.B.bar ℓ U)
          (A.B.bar ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.pl ℓ).T.o)).toReal :=
        ENNReal.toReal_mono finite ((A.pl ℓ).T.rel_anti_right _ (sup_le_sup_right hY' _))
    _ = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * ValLat.rel U U' := by
        rw [ValLat.rel, FiniteLengthSystem.val_eq_length, FiniteLengthSystem.val_eq_length, mul_sub]
        linarith

end AbcNumberFields.DegreeFree.Laws.LengthLaws₂
