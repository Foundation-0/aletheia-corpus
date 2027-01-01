import ExteriorHigh.FlowTables

/-! Linkage, logging and separation of supports for full branching. Adapted from RaceSample, RaceSupports and RaceBranch. -/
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

open Foundations.Band
open Foundations.Race (Logged Listed Link)
variable {C : Z}
namespace Execution
variable {s : State} {x : Play (Letter X)} {r : Play (Letter P)}
  {c : ℕ → State} {t : ℕ → Round}
variable (h : Execution M P s x r c t) (d : Supply C) (v : playZ r ∈ C)
include h d v

theorem listed (n : ℕ) : Listed C (c n) := by
  have p := d.eval v (d.nat n) (isFunc_unique (play_isFunc r)) ((at_nat r n).mpr rfl)
  rw [h.trace] at p
  obtain ⟨k,w⟩ := d.parts p
  exact ⟨(d.parts w).2,(d.parts (d.parts (d.parts k).2).2).2⟩

theorem logged (n : ℕ) : Logged C (c n) (t n) := by
  have l := (h.pre (n+1)).src
  have e := l.save n (by rw [h.length]; omega)
  have p := d.eval (h.listed d v (n+1)).cache (d.nat n) l.unique e
  rw [h.previous (Nat.lt_succ_self n)] at p
  obtain ⟨a,b⟩ := d.parts p
  obtain ⟨f,g⟩ := d.parts a
  obtain ⟨i,j⟩ := d.parts b
  obtain ⟨u,w⟩ := d.parts (d.parts f).2
  exact ⟨u,(d.parts w).1,(d.parts w).2,(d.parts g).1,
    (d.parts (d.parts (d.parts i).1).2).1,(d.parts j).1,(d.parts j).2⟩

end Execution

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

namespace Execution
variable {s : State} {x : Play (Letter X)} {r : Play (Letter P)}
  {c : ℕ → State} {t : ℕ → Round}
variable (h : Execution M P s x r c t)
include h

theorem branch (n : ℕ) : ((t n).b.i = 0 ∧ (t n).r.d = (c n).s.d ∧ (t n).r.t = root) ∨
    ∃ l < n, ∃ j, Link M x (c n) (t l) (t n) j := by
  rcases (h.pre n).route with ⟨a,_,b,e,_⟩|⟨i,l,p,y,j,f,g,w⟩
  · exact .inl ⟨a,b,e⟩
  obtain ⟨d,u,a,b,o,_⟩ := p
  rw [h.length] at u
  rw [h.previous u] at o f g w
  rw [h.previous (d.trans_lt u)] at f w
  change (t l).b.i = i at o
  subst i
  have z : (t n).r.d = (t l).r.d.map y j := congrArg Landing.d g
  have v : (t n).r.d.Q = y := congrArg Deck.Q z
  have q : (t n).left = j (t l).a.I := by
    rw [Round.left,ite_eq_right (show (t n).b.k ≠ 0 by rw [b]; omega)]
    exact congrArg Landing.H g
  refine .inr ⟨l,u,j,a,?_,congrArg Landing.G g,?_,w⟩
  · rw [v]; exact z
  rw [v,q]
  exact f.move

end Execution

end
end UniversalDet.ExteriorHigh.Flow
