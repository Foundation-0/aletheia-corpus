import UniversalDet.FinalModel

/-! The class to which we apply the external results is nonempty
given the large cardinal alone, independently of those results. -/
namespace UniversalDet.Construction
open ZFSet Forcing Search.Code Limit

theorem nonvacuity {Ω : Cardinal.{0}} (v : Vopenka Ω) :
    ∃ W, ModelsZFC W ∧ (W : Set Z).Countable ∧ UnboundedExtendibles W ∧
      ∀ δ, ExtendibleIn W δ → ∃ E, Collapsed W δ E := by
  let L : Language := ⟨.eq 0 0,.eq 0 0⟩
  have zero : Ready Ω (chain Ω L) 0 := by
    refine ⟨?_,fun _ h => (not_lt_of_ge bot_le h).elim⟩
    intro i hi
    obtain rfl := le_antisymm hi bot_le
    rw [start]
    exact base_stage v.1
  have lt : 0 < Ω.ord := Cardinal.ord_pos.mpr v.1.pos
  obtain ⟨J,_,f,same⟩ := zero.padding (build 0) start v lt
  obtain ⟨P,R,c,B,u,_⟩ := restore_at v zero lt (build 0) start f same
  have cnt := extension_countable (c.collapse.stage_count c.frame.bound) c.G
  exact ⟨_,u.model,cnt,u.extendibles,fun _ h => collapse_exists u.model cnt h.2.1.1⟩

end UniversalDet.Construction
