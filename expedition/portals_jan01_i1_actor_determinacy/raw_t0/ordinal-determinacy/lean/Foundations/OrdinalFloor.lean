import Foundations.ClosedBridge

/-! No elementary map between transitive universes lowers an ordinal.
Consequently the tower target contains the old ordinals. -/
namespace UniversalDet.Foundations.Sealing
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Berkeley
variable {D M V W X A S B C Y P R t g : Z} {δ κ η α : Ord}

theorem floor (m : ModelsZF M) (j : Image M) (ha : α.toZFSet ∈ M) :
    α ≤ (j.map α.toZFSet).rank := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    apply le_of_not_gt
    intro lt
    have w := Ordinal.toZFSet_mem_toZFSet_iff.mpr lt
    have k := m.trans _ ha w
    exact (not_lt_of_ge (ih _ lt k)) (rank_lt_of_mem ((j.elem.mem k ha).mp w))

theorem same_ordinals (m : ModelsZF M) (j : Image M) (ha : α.toZFSet ∈ M) :
    α.toZFSet ∈ j.target := by
  have o := maps_ordinal j.elem m.trans j.trans ha (isOrdinal_toZFSet _)
  rcases (floor m j ha).eq_or_lt with h|h
  · rw [h,o.toZFSet_rank_eq]
    exact j.elem.maps ha
  have t := Ordinal.toZFSet_mem_toZFSet_iff.mpr h
  rw [o.toZFSet_rank_eq] at t
  exact j.trans _ (j.elem.maps ha) t

theorem small_onto (m : ModelsZFC M) (sc : SupercompactIn M δ) (hx : X ∈ rankIn M δ)
    (ne : X.Nonempty) : ∃ β < δ, ∃ f ∈ M, Onto β.toZFSet X f := by
  have lim := sc.2.1.limit m.1 sc.1.le
  have l := lim.succ_lt (rankIn_iff.mp hx).2
  obtain ⟨β,lt,f,hf,o⟩ := Magidor.small_rank m sc l
  have d := m.1.trans _ sc.2.1.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  obtain ⟨g,hg,p⟩ := UniversalDet.Columns.total m.1 d (Preserve.low hx) ne hf
    (isFunc_unique o.1) (fun _ t => o.2 _ (rankIn_iff.mpr
      ⟨m.1.trans _ (Preserve.low hx) t,(rank_lt_of_mem t).trans (lt_succ _)⟩))
  exact ⟨_,lt,_,hg,p⟩

end
end UniversalDet.Foundations.Sealing
