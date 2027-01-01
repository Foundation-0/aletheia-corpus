import ExteriorHigh.FlowInput

/-! The append step of RaceAppend and RaceSave with the fixed-bound invariant. -/
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary
open Foundations.Race (AtNode Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round map_root search_child stay reply shift query
  length_eq common below init)
variable {M P X Y Z' : Z} {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j k : Z → Z} {Λ Γ : Type 1}

structure Advance (M P X : Z) (c : State) (t : Round) (x q b : Z) : Prop where
  pre : Prepared M P X c t
  letter : x ∈ X
  lower : LowerTo c t x q b

namespace Advance
variable {c : State} {t : Round} {x q b : Z} {i : ℕ} (d : Advance M P X c t x q b)
include d

theorem push :
    IsFunc (natZ (c.n + 1)) (t.j c.s.d.K) q ∧ t.j c.s.p ⊆ q ∧
      pair (natZ c.n) (t.past c x).note ∈ q := by
  have h := d.pre
  have u := h.target
  obtain ⟨_,_,_,z,_,a,n,i,f,k,_,s,g,j,r⟩ := d.lower
  obtain ⟨m,rfl⟩ := omegaZ_cases i
  have e := length_eq f u.len
  subst m
  obtain rfl := (succ_iff _ _).mp s
  obtain rfl := (record_iff u.cut h.member (u.cut.trans _ u.letter d.letter)).mp a
  exact ⟨g,fun _ p => j _ p,r⟩

theorem on : On M P X (c.n + 1) ((t.frame c).push q b) := by
  obtain ⟨a,_,⟨_,_,rfl,e⟩,_⟩ := d.lower
  have h := d.pre.target
  exact ⟨⟨h.ready,h.letter,h.start,h.board,h.ranks,h.rule⟩,a,e,d.push.1⟩

theorem same {I : Z} (i : I ∈ t.j t.b.I) : ambient t.r.d.Q I = ambient t.y I := by
  have y := d.pre.action.move
  have h := y.shift
  exact common h.host.1 h.target.1 h.hi h.bound h.cod y.rich i

theorem store : Stored M P ((t.frame c).push q b) c.n (t.past c x) := by
  have h := d.pre
  have a := h.ans
  have i := h.action.sub h.action.point
  exact ⟨h.landed.ready,h.landed.node,a.1,a.2.1,h.landed.ready.board.answer_rich a,
    a.2.2.2.2.2.2.2,d.same (fst_in h.action.move.rich.level.trans i),d.push.2.2⟩

theorem preserve (l : i < c.n) : Stored M P ((t.frame c).push q b) i (c.past i) := by
  have h := d.pre
  have a := h.src.valid i l
  have m := h.chosen
  have z := h.action.move
  have v := (h.src.covers m l).2
  have e := (below h.landed.same m.dom v).trans (d.same (z.rich.level.trans _ z.shift.mid v))
  refine ⟨a.ready,a.node,a.low,a.arg,a.rich,a.decode,a.same.trans e,d.push.2.1 ?_⟩
  have u := h.src.on
  have r := (z.step.elem.mem (u.model.trans _ u.position a.entry) u.position).mp a.entry
  rwa [z.step.fixes _ (m.cover a.entry)] at r

end Advance

theorem Advance.sound {c : State} {t : Round} {x q b : Z} (d : Advance M P X c t x q b) :
    Sound M P X (c.append t x q b) := by
  have h := d.pre.src
  have f : ∀ z, pair (natZ c.n) z ∉ c.cache := fun z i => (lt_irrefl _) (h.short _ z i)
  refine ⟨d.on,?_,?_,?_,?_⟩
  · intro a y z i k
    rcases mem_insert_iff.mp i with i|i <;> rcases mem_insert_iff.mp k with k|k
    · exact (pair_inj.mp (i.trans k.symm)).2
    · obtain ⟨rfl,_⟩ := pair_inj.mp i
      exact (f _ k).elim
    · obtain ⟨rfl,_⟩ := pair_inj.mp k
      exact (f _ i).elim
    exact h.unique i k
  · intro i y l
    rcases mem_insert_iff.mp l with j|j
    · rw [natZ_inj.mp (pair_inj.mp j).1]
      exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (h.short _ _ j)
  · intro i l
    rcases Nat.lt_succ_iff.mp l |>.eq_or_lt with rfl|v
    · rw [State.last]
      exact mem_insert _ _
    rw [State.old _ _ _ _ v]
    exact mem_insert_iff.mpr (.inr (h.save _ v))
  intro i l
  rcases Nat.lt_succ_iff.mp l |>.eq_or_lt with rfl|v
  · rw [State.last]; exact d.store
  rw [State.old _ _ _ _ v]
  exact d.preserve v

variable {d : Stream M P Λ} {c : Λ → State} {t : Λ → Round} {x q b : Λ → Z}

end
end UniversalDet.ExteriorHigh.Flow
