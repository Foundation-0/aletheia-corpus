import Foundations.Model

/-! Basic facts about each individual L(X)[F] and the ordinal
content of the union. The seed X is already transitive. -/
namespace UniversalDet.Foundations.Construct
noncomputable section
open ZFSet Search.Code.Listing
variable {M X F a b : Z} {α β : Ord}

theorem ordinal_in (t : X.IsTransitive) (α : Ord) : α.toZFSet ∈ stage X F (α+1) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases h : α.toZFSet ∈ stage X F α
    · exact mono (Order.lt_succ α).le h
    have sub : α.toZFSet ⊆ stage X F α := by
      intro x hx
      obtain ⟨β,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
      exact mono (Order.succ_le_iff.mpr l) (ih _ l)
    rw [step t,mem_next]
    have c : Expressible (fun _ (v : Option (Fin 0) → Z) => OrdinalTest (v none)) := by
      unfold OrdinalTest
      firstOrder
    obtain ⟨p,k⟩ := c
    refine ⟨sub,0,p,fun i => i.elim0,fun i => i.elim0,?_⟩
    intro x hx
    have tr := trans (F := F) t α
    rw [k _ tr _ _ (by rintro (_|i); exact hx; exact i.elim0)]
    change x ∈ α.toZFSet ↔ OrdinalTest x
    rw [ordinal_iff]
    refine ⟨fun e => (isOrdinal_toZFSet _).mem e,fun o => ?_⟩
    rcases Arena.compare o (isOrdinal_toZFSet α) with l|l|l
    · exact l
    · exact (h (l ▸ hx)).elim
    exact (h (tr _ hx l)).elim

def sectionL (M X F : Z) := M.sep (RelL M X F)

theorem subset (M X F : Z) : sectionL M X F ⊆ M := sep_subset

variable (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M)
include m hx hf

theorem mem_section : a ∈ sectionL M X F ↔ ∃ α : Ord, α.toZFSet ∈ M ∧ a ∈ stage X F α := by
  unfold sectionL
  rw [mem_sep,rel_iff m hx hf]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨_,hi,k⟩ := h
  exact m.trans _ (stage_value m hx hf hi).1 k

theorem ordinal (t : X.IsTransitive) (ha : α.toZFSet ∈ M) : α.toZFSet ∈ sectionL M X F :=
  (mem_section m hx hf).mpr ⟨α+1,by rw [Ordinal.toZFSet_add_one]; exact m.adjoin ha ha,
    ordinal_in t _⟩

theorem transitive (t : X.IsTransitive) : (sectionL M X F).IsTransitive := by
  intro x h y k
  obtain ⟨_,hi,e⟩ := (mem_section m hx hf).mp h
  exact (mem_section m hx hf).mpr ⟨_,hi,trans t _ _ e k⟩

theorem stage_mem (hi : α.toZFSet ∈ M) : stage X F α ∈ sectionL M X F :=
  (mem_section m hx hf).mpr ⟨α+1,by rw [Ordinal.toZFSet_add_one]; exact m.adjoin hi hi,
    mem_stage.mpr (.inr ⟨_,Order.lt_succ α,self_def _ _⟩)⟩

theorem defined (hi : α.toZFSet ∈ M) (h : Definable (stage X F α) F a) :
    a ∈ sectionL M X F :=
  (mem_section m hx hf).mpr ⟨α+1,by rw [Ordinal.toZFSet_add_one]; exact m.adjoin hi hi,
    mem_stage.mpr (.inr ⟨_,Order.lt_succ α,h⟩)⟩

end
end UniversalDet.Foundations.Construct

namespace UniversalDet.Foundations.Berkeley
open ZFSet Construct
variable {M z : Z}

theorem ordinals (m : ModelsZF M) (hz : z ∈ M) (o : z.IsOrdinal) : z ∈ (N M).carrier := by
  have h : (0 : Ord).toZFSet ∈ M := by simpa using m.empty
  rw [← o.toZFSet_rank_eq] at hz ⊢
  exact (mem_iff m).mpr ⟨_,h,z.rank+1,by rw [Ordinal.toZFSet_add_one]; exact m.adjoin hz hz,
    ordinal_in (base_trans _ _) _⟩

end UniversalDet.Foundations.Berkeley
