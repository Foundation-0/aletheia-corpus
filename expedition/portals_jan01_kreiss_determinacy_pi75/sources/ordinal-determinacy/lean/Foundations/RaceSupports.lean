import Foundations.RaceSample

/-! The two supports of a round increase strictly. A root uses
the reply domain as the support for the identity step. -/
namespace UniversalDet.Foundations.Race
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M P X Y Z' : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}
open Program Auxiliary
variable {Λ Γ : Type 1}
open Band
variable {C Q R S T E K U V G F A B I J L H D a w : Z}

def Round.left (t : Round) := if t.b.k = 0 then t.a.I else t.r.H
def Round.right (t : Round) := t.j t.b.I

namespace Prepared
variable {c : State} {t : Round} (h : Prepared M P X c t)
include h

theorem response_rich : Lift.Rich t.r.d.Q t.a.I :=
  h.landed.ready.board.answer_rich h.ans

theorem high : t.r.H ∈ t.a.I := h.ans.2.2.2.2.1

theorem above : t.b.I ∈ t.a.I := by
  rcases h.landed.bound with e|i
  · rw [e]; exact h.high
  exact h.response_rich.level.trans _ h.high i

theorem label : X ∈ t.a.I := h.response_rich.level.trans _ h.above h.chosen.letter

theorem below : t.a.I ∈ t.right :=
  fst_in h.action.move.rich.level.trans (h.action.sub h.action.point)

theorem middle : t.left ∈ t.r.d.K ∧ t.left ∈ t.right := by
  unfold Round.left
  split
  · exact ⟨h.ans.1,h.below⟩
  exact ⟨h.landed.support,h.action.move.rich.level.trans _ h.below h.high⟩

theorem first : t.left ∈ c.s.d.K ∧ Lift.Rich c.s.d.Q t.left ∧ t.b.I ∈ t.left := by
  rcases h.route with ⟨_,k,e,_⟩|⟨i,l,a,y,j,f,g,_⟩
  · rw [← e,Round.left,ite_eq_left k]
    exact ⟨h.ans.1,h.response_rich,h.above⟩
  have z := (h.src.valid _ a.2.1)
  have b : t.b.k ≠ 0 := by rw [a.2.2.2.1]; omega
  have v : t.r.H = j (c.past l).ans.I := congrArg Landing.H g
  rw [Round.left,ite_eq_right b,v]
  exact ⟨f.small,f.move.shift.cod,(FromParent.input f z).2.2⟩

theorem second : t.right ∈ t.r.d.K ∧ Lift.Rich t.r.d.Q t.right :=
  ⟨h.action.small,h.action.move.shift.cod⟩

theorem even : t.right ∈ t.j c.s.d.K :=
  (h.action.move.step.elem.mem (h.src.on.model.trans _ h.src.on.ready.board.top h.chosen.low)
    h.src.on.ready.board.top).mp h.chosen.low

end Prepared

theorem Logged.left {s : State} {t : Round} (h : Logged C s t) : t.left ∈ C := by
  unfold Round.left
  split
  · exact h.reply
  exact h.support

namespace Execution
variable {s : State} {x : Play (Letter X)} {r : Play (Letter P)}
  {c : ℕ → State} {t : ℕ → Round}
variable (h : Execution M P s x r c t)
include h

theorem gap (n : ℕ) : (t n).right ∈ (t (n+1)).left := by
  have m := h.pre (n+1)
  have v := (m.src.covers m.chosen (i := n) (by rw [h.length]; omega)).1
  rw [h.previous (Nat.lt_succ_self n)] at v
  exact m.first.2.1.level.trans _ m.first.2.2 v

theorem target (n : ℕ) : (t n).right ∈ (c (n+1)).s.d.K := by
  obtain ⟨_,_,_,e⟩ := h.next n
  rw [e]
  exact (h.pre n).even

end Execution
end
end UniversalDet.Foundations.Race
