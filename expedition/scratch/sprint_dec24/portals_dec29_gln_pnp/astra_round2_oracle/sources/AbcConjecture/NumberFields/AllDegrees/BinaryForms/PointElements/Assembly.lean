import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.Data
open AbcNumberFields.DegreeFree

theorem formDataExists_of (hE : ShiftLeError) (hR : ExistsPointElementBounds) (hF : FormDataOfPointElements) : FormDataExists := by
  intro F _ _ q r K G H a b hr hG hH hc hb hv hh
  obtain ⟨j, z, s₀, n₀, M, hz⟩ := hR F q r K G H a b hr hG hH hc hb hv ((hE F q r H hr hH).trans hh)
  exact ⟨j, _, z, s₀, n₀, M, hF F q r K G H _ _ j z s₀ n₀ M hr hH hh hz⟩

end AbcNumberFields.DegreeFree.Form.Data
