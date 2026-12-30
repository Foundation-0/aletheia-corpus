import AbcConjecture.NumberFields.AllDegrees.Laws.LengthStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

variable {A₀ : Arith} {F : Type} [Field F] [NumberField F] (B : ArithOver A₀ F)

private theorem rel_bar_sup_op_ne_top (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U U' : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.bar ℓ U) (B.bar ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (RelLength.rel_anti_right _ _ le_sup_right)
  rw [B.rel_scalar ℓ a U ha]
  exact ENNReal.ofReal_ne_top

private theorem lenMod_triangle (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U U' U'' : B.M.Sub Unit) :
    B.lenMod ℓ a U U'' ≤ B.lenMod ℓ a U U' + B.lenMod ℓ a U' U'' := by
  unfold ArithOver.lenMod
  set o := B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o
  have hsup : (B.pl ℓ).T.rel (B.bar ℓ U' ⊔ o) (B.bar ℓ U'' ⊔ o) ≤
      (B.pl ℓ).T.rel (B.bar ℓ U') (B.bar ℓ U'' ⊔ o) := by
    have h := RelLength.rel_sup_le (B.pl ℓ).T.toPreLen (B.bar ℓ U') (B.bar ℓ U'' ⊔ o) o
    rwa [sup_assoc, sup_idem] at h
  have hle : (B.pl ℓ).T.rel (B.bar ℓ U) (B.bar ℓ U'' ⊔ o) ≤
      (B.pl ℓ).T.rel (B.bar ℓ U) (B.bar ℓ U' ⊔ o) + (B.pl ℓ).T.rel (B.bar ℓ U') (B.bar ℓ U'' ⊔ o) :=
    (RelLength.rel_triangle _ _ (B.bar ℓ U' ⊔ o) _).trans (add_le_add le_rfl hsup)
  rw [← ENNReal.toReal_add (rel_bar_sup_op_ne_top B ℓ ha U U') (rel_bar_sup_op_ne_top B ℓ ha U' U'')]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨rel_bar_sup_op_ne_top B ℓ ha U U', rel_bar_sup_op_ne_top B ℓ ha U' U''⟩) hle

theorem lengthTriangle : LengthTriangle := by
  intro A q a U U' U'' ha
  unfold ArithOver.lenOff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (lenMod_triangle A.B ℓ ha U U' U'') (Real.log_natCast_nonneg _)

end AbcNumberFields.DegreeFree.Laws
