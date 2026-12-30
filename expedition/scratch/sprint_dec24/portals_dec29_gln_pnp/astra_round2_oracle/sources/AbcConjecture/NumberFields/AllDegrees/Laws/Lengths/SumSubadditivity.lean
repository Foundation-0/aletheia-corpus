import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.Statement

open scoped ENNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.LengthLaws₂
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcNumberFields.DegreeFree.Laws

namespace LenModSup

theorem toReal_le_add_three {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞) (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem rel_bar_sup_op_ne_top {A₀ : Arith} {F : Type} [Field F] [NumberField F] (B : ArithOver A₀ F)
    (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U V : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.bar ℓ U) (B.bar ℓ V ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (RelLength.rel_anti_right _ _ le_sup_right)
  rw [B.rel_scalar ℓ a U ha]
  exact ENNReal.ofReal_ne_top

end LenModSup

open LenModSup in
theorem lenModSup : SupDefSummable → LenModSup := by
  intro h A ℓ a U U' V ha hU hU'
  unfold ArithOver.lenMod ArithOver.supDef
  exact toReal_le_add_three (WindowLength.rel_le_add_defect _ _ _ _)
    (rel_bar_sup_op_ne_top A.B ℓ ha U V) (rel_bar_sup_op_ne_top A.B ℓ ha U' V) ((h A U U' hU hU').1 ℓ)

end AbcNumberFields.DegreeFree.Laws.LengthLaws₂
