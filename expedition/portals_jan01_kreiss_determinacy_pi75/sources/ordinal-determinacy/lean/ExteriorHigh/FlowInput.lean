import ExteriorHigh.FlowPrepared

/-! Compute a successor for each letter, specializing RaceLetter without any player-specific selection. -/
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

def Lower (c : State) (t : Round) (x : Z) := Down t.y omegaZ (t.j c.s.d.K)
  (t.j c.s.B) (t.j c.s.F) (t.j c.s.p) (t.j c.s.a) t.bid.v t.a.w x

def LowerTo (c : State) (t : Round) (x q b : Z) := Update t.y omegaZ (t.j c.s.d.K)
  (t.j c.s.B) (t.j c.s.F) (t.j c.s.p) (t.j c.s.a) t.bid.v t.a.w x q b

def pickNext : Batch (Fin 9) 2 := fun W v w =>
  Update W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (w 0) (w 1)

theorem next_code : Block.Code pickNext := fun f g =>
  update_code (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (g 0) (g 1)

theorem Prepared.inputs {c : State} {t : Round} (h : Prepared M P X c t) {z : Z}
    (e : z ∈ t.y) : InModel t.y (Race.args c t z) := by
  have m := h.target
  have u := h.action.move.step.elem
  have a := h.src.on
  intro i; fin_cases i
  exact m.model.omega_mem; exact m.ready.board.top; exact m.board; exact m.ranks
  exact m.position; exact m.rank
  · change t.bid.v ∈ t.y
    rw [← h.proposal]
    exact u.maps (a.model.trans _ a.ready.board.top (proposal_mem a.cut _ _ h.chosen.low
      h.chosen.arg))
  exact m.model.trans _ m.ready.board.top h.member
  exact e

variable {d : Stream M P Λ} {c : Λ → State} {t : Λ → Round} {x : Λ → Z}

theorem successors (z : Round.Read d c t) (u : ∀ l, Prepared M P X (c l) (t l))
    (e : Can d x) (a : ∀ l, x l ∈ X) (p : ∀ l, Lower (c l) (t l) (x l)) :
    ∃ q b : Λ → Z, Can d q ∧ Can d b ∧ ∀ l, LowerTo (c l) (t l) (x l) (q l) (b l) := by
  obtain ⟨w,r,h⟩ := query (v := fun l => Race.args (c l) (t l) (x l)) z.frame.deck.model
    (z.args e) next_code (fun l => (u l).target.model.trans)
    (fun l => (u l).inputs ((u l).target.model.trans _ (u l).target.visible (a l))) (by
      intro l
      have m := (u l).target
      obtain ⟨q,i,b,j,g⟩ := p l
      exact ⟨![q,b],by
        intro n; fin_cases n; exact m.model.trans _ m.board i; exact j,g⟩)
  exact ⟨_,_,r 0,r 1,fun l => (h l).2⟩

end
end UniversalDet.ExteriorHigh.Flow
