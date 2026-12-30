import AbcConjecture.NumberFields.AllDegrees.WittCalculus.AdicPoints

namespace AbcNumberFields.DegreeFree.Calc
open BlockC

theorem tplOnePlace : TemplateOnePlace := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end AbcNumberFields.DegreeFree.Calc
