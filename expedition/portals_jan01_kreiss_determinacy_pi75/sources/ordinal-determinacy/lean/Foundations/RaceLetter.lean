import Foundations.RacePrepared

/-! Select a visible output before the other player's move. The same
prepared round then accepts every letter that can occur in a play
following the strategy. -/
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

def Lower (c : State) (t : Round) (x : Z) := Down t.y omegaZ (t.j c.s.d.K)
  (t.j c.s.B) (t.j c.s.F) (t.j c.s.p) (t.j c.s.a) t.bid.v t.a.w x

def LowerTo (c : State) (t : Round) (x q b : Z) := Update t.y omegaZ (t.j c.s.d.K)
  (t.j c.s.B) (t.j c.s.F) (t.j c.s.p) (t.j c.s.a) t.bid.v t.a.w x q b

def args (c : State) (t : Round) (z : Z) :=
  ![omegaZ,t.j c.s.d.K,t.j c.s.B,t.j c.s.F,t.j c.s.p,t.j c.s.a,t.bid.v,t.a.w,z]

def pickLetter : Batch (Fin 9) 1 := fun W v w =>
  w 0 ∈ v 8 ∧ Down W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (w 0)

def pickNext : Batch (Fin 9) 2 := fun W v w =>
  Update W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (w 0) (w 1)

theorem letter_code : Block.Code pickLetter := by
  intro β f g
  unfold pickLetter
  apply Expressible.conj (by firstOrder)
  apply down_code

theorem next_code : Block.Code pickNext := fun f g =>
  update_code (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (g 0) (g 1)

theorem Prepared.inputs {c : State} {t : Round} (h : Prepared M P X c t) {z : Z}
    (e : z ∈ t.y) : InModel t.y (args c t z) := by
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

theorem Round.Read.args (z : Round.Read d c t) (e : Can d x) :
    ∀ i, Can d (fun l => Race.args (c l) (t l) (x l) i) := by
  intro i; fin_cases i
  exact d.lit d.base.inner.1.omega_mem; exact z.frame.deck.top; exact z.frame.board
  exact z.frame.ranks; exact z.frame.pos; exact z.frame.ord; exact z.bid.code
  exact z.ans; exact e

theorem letters (z : Round.Read d c t) (u : ∀ l, Prepared M P X (c l) (t l)) (x : X ∈ P) :
    ∃ o : Λ → Z, Can d o ∧ ∀ l, o l ∈ X ∧ Lower (c l) (t l) (o l) := by
  obtain ⟨w,r,h⟩ := query (v := fun l => Race.args (c l) (t l) X) z.frame.deck.model
    (z.args (d.lit x)) letter_code (fun l => (u l).target.model.trans)
    (fun l => (u l).inputs (u l).target.visible) (by
      intro l
      have m := (u l).target
      obtain ⟨o,i,g⟩ := (u l).lower
      exact ⟨fun _ => o,fun _ => m.model.trans _ m.visible i,i,g⟩)
  exact ⟨_,r 0,fun l => (h l).2⟩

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
        intro n; fin_cases n; exact m.model.trans _ m.board i; exact m.model.trans _ m.rank j,g⟩)
  exact ⟨_,_,r 0,r 1,fun l => (h l).2⟩

end
end UniversalDet.Foundations.Race
