import Foundations.Definable
import UniversalDet.LimitRecurrence

/-! The relativized constructible hierarchy over a transitive seed.
At index α take the seed and the definable subsets at all earlier
indices. For a transitive seed this is the usual cumulative recursion. -/
namespace UniversalDet.Foundations.Construct
noncomputable section
open ZFSet
variable {X F x : Z} {α β : Ord}

def stage (X F : Z) (α : Ord) : Z :=
  X ∪ ⋃₀ (ZFSet.range (fun b : ↥α.toZFSet =>
    next (stage X F b.val.rank) F))
termination_by α
decreasing_by
  exact (rank_lt_of_mem b.property).trans_eq (Ordinal.rank_toZFSet _)

theorem mem_stage : x ∈ stage X F α ↔
    x ∈ X ∨ ∃ β < α, Definable (stage X F β) F x := by
  rw [stage,mem_union]
  apply or_congr_right
  constructor
  · intro h
    obtain ⟨A,ha,u⟩ := mem_sUnion.mp h
    obtain ⟨b,rfl⟩ := mem_range.mp ha
    exact ⟨b.val.rank,(rank_lt_of_mem b.property).trans_eq (Ordinal.rank_toZFSet _),mem_next.mp u⟩
  rintro ⟨β,l,t⟩
  let b : ↥α.toZFSet := ⟨β.toZFSet,Ordinal.toZFSet_mem_toZFSet_iff.mpr l⟩
  have k : x ∈ next (stage X F b.val.rank) F := by
    change x ∈ next (stage X F β.toZFSet.rank) F
    rw [Ordinal.rank_toZFSet]
    exact mem_next.mpr t
  exact mem_sUnion_of_mem k (mem_range.mpr ⟨b,rfl⟩)

theorem mono (l : β ≤ α) : stage X F β ⊆ stage X F α := by
  intro x h
  rcases mem_stage.mp h with k|⟨i,t,r⟩
  · exact mem_stage.mpr (.inl k)
  exact mem_stage.mpr (.inr ⟨_,t.trans_le l,r⟩)

theorem trans (hx : X.IsTransitive) (α : Ord) : (stage X F α).IsTransitive := by
  intro a ha x h
  rcases mem_stage.mp ha with k|⟨i,t,r⟩
  · exact mem_stage.mpr (.inl (hx _ k h))
  exact mono t.le (r.1 h)

theorem self_def (X F : Z) : Definable X F X :=
  ⟨fun _ h => h,0,.eq none none,fun i => i.elim0,fun i => i.elim0,
    fun _ h => ⟨fun _ => rfl,fun _ => h⟩⟩

theorem member_def (hx : X.IsTransitive) (h : x ∈ X) : Definable X F x :=
  ⟨fun _ k => hx _ h k,1,.mem none (some 0),fun _ => x,fun _ => h,fun _ _ => Iff.rfl⟩

theorem initial (X F : Z) : stage X F 0 = X := by
  ext x
  rw [mem_stage]
  exact or_iff_left (fun ⟨_,l,_⟩ => (not_lt_of_ge bot_le) l)

theorem step (hx : X.IsTransitive) : stage X F (α+1) = next (stage X F α) F := by
  ext x
  rw [mem_stage,mem_next]
  constructor
  · intro h
    apply Or.elim (b := x ∈ stage X F α) (a := Definable (stage X F α) F x) _ id
      (member_def (trans hx α))
    rcases h with h|⟨i,l,d⟩
    · exact .inr (mem_stage.mpr (.inl h))
    rcases (Order.lt_succ_iff.mp l).eq_or_lt with rfl|lt
    · exact .inl d
    exact .inr (mem_stage.mpr (.inr ⟨i,lt,d⟩))
  exact fun d => .inr ⟨_,Order.lt_succ α,d⟩

theorem limit (h : Order.IsSuccLimit α) : x ∈ stage X F α ↔ ∃ i < α, x ∈ stage X F i := by
  constructor
  · intro k
    rcases mem_stage.mp k with u|⟨i,l,r⟩
    · exact ⟨0,h.bot_lt,mem_stage.mpr (.inl u)⟩
    exact ⟨_,h.succ_lt l,mem_stage.mpr (.inr ⟨_,Order.lt_succ i,r⟩)⟩
  exact fun ⟨_,l,k⟩ => mono l.le k

end
end UniversalDet.Foundations.Construct
