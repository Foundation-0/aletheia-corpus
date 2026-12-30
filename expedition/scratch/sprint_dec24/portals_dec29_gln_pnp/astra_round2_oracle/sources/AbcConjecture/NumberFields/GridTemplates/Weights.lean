import AbcConjecture.NumberFields.GridTemplates.Stages

open scoped NNReal
namespace AbcNumberFields.BlockC.Gridded
open AbcNumberFields.E AbcNumberFields.E.Homog

variable [Size]

theorem templateWeightLeOne_holds₂ : TemplateWeightLeOne := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ Size.sz k := by have := Size.big k; omega
  have hM : ∀ m : ι, mainTowerWeight₂ x m ≤ 1 := fun m => by
    unfold mainTowerWeight₂
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show templateWeight₂ x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end AbcNumberFields.BlockC.Gridded
