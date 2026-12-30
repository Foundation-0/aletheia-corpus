import AbcConjecture.NumberFields.Effective.Homogenization.StatementFractionCalculus

open scoped NNReal
namespace AbcNumberFields.E.Homog
open AbcNumberFields.BlockC

theorem templateWeightLeOne_holds : TemplateWeightLeOne := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ szC k := by
    unfold szC
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hM : ∀ m : ι, mainTowerWeight x m ≤ 1 := fun m => by
    unfold mainTowerWeight
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show templateWeight x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end AbcNumberFields.E.Homog
