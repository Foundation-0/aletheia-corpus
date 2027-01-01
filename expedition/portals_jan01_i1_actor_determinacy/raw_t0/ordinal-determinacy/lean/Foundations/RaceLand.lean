import Foundations.RaceShift

/-! Landing on a node produces a response with a large domain,
and a request for a shift from the even model. -/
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

structure Landing where
  d : Deck
  t : Z
  H : Z
  G : Z

def Landing.pack (r : Landing) := pair r.d.pack (pair r.t (pair r.H r.G))

structure Landed (M P : Z) (s : Frame) (b : Bid) (r : Landing) : Prop where
  ready : Ready M P r.d
  node : r.t ∈ r.d.T
  code : AtNode r.d.Q omegaZ r.d.K r.d.D r.t b.u
  support : r.H ∈ r.d.K
  bound : b.I = r.H ∨ b.I ∈ r.H
  same : ambient s.d.Q b.I = ambient r.d.Q b.I

structure Answer where
  I : Z
  A : Z

def Answer.w (a : Answer) := pair a.I a.A

def Answered (b : Bid) (r : Landing) (a : Answer) :=
  Reply r.d.Q omegaZ r.d.K r.d.T r.d.E r.d.D r.d.R r.t b.u r.H a.I a.A a.w

variable {d : Stream M P Λ} {s : Λ → Frame} {b : Λ → Bid} {r : Λ → Landing}

structure Landing.Read (d : Stream M P Λ) (r : Λ → Landing) : Prop where
  deck : Deck.Read d (fun l => (r l).d)
  node : Can d (fun l => (r l).t)
  sup : Can d (fun l => (r l).H)
  graph : Can d (fun l => (r l).G)

theorem Landing.unpack (h : Can d (fun l => (r l).pack)) : Landing.Read d r := by
  unfold Landing.pack at h
  exact ⟨Deck.unpack h.left,h.right.left,h.right.right.left,h.right.right.right⟩

theorem Landing.Read.code (h : Landing.Read d r) : Can d (fun l => (r l).pack) :=
  h.deck.code.pair (h.node.pair (h.sup.pair h.graph))

def respond : Batch (Fin 9) 3 := fun W v p =>
  Reply W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (p 0) (p 1) (p 2)

theorem respond_code : Block.Code respond := fun i j =>
  reply_code (i 0) (i 1) (i 2) (i 3) (i 4) (i 5) (i 6) (i 7) (i 8) (j 0) (j 1) (j 2)

theorem Landed.low {s : Frame} {b : Bid} {r : Landing} (h : Landed M P s b r) :
    b.u ∈ r.d.K := by
  obtain ⟨_,_,_,_,i,_,a,e,_⟩ := h.code
  rw [e]
  exact h.ready.board.cut.ordered i a

theorem reply (k : Landing.Read d r) (v : Bid.Read d b)
    (e : ∀ l, Landed M P (s l) (b l) (r l)) :
    ∃ a : Λ → Answer, Can d (fun l => (a l).w) ∧ ∀ l, Answered (b l) (r l) (a l) := by
  let f := fun l => ![omegaZ,(r l).d.K,(r l).d.T,(r l).d.E,(r l).d.D,
    (r l).d.R,(r l).t,(b l).u,(r l).H]
  obtain ⟨w,c,t⟩ := query (v := f) k.deck.model (by
    intro i; fin_cases i
    exact d.lit d.base.inner.1.omega_mem; exact k.deck.top; exact k.deck.tree; exact k.deck.edges
    exact k.deck.rows; exact k.deck.moves; exact k.node; exact v.low.pair v.arg; exact k.sup)
    respond_code (fun l => (e l).ready.board.model.trans) (by
      intro l i
      have h := e l
      have a := h.ready.board
      fin_cases i
      exact a.model.omega_mem; exact a.top; exact a.tree; exact a.edges; exact a.rows
      exact a.moves; exact a.model.trans _ a.tree h.node; exact a.model.trans _ a.top h.low
      exact a.model.trans _ a.top h.support) (by
        intro l
        have h := e l
        have a := h.ready.board
        obtain ⟨I,i,A,u,y,g,p⟩ := a.play _ h.node _ h.low h.code _ h.support
        exact ⟨![I,A,y],by
          intro n; fin_cases n; exact a.model.trans _ a.top i; exact a.model.trans _ a.top u
          exact a.model.trans _ a.top g,p⟩)
  refine ⟨fun l => ⟨w l 0,w l 1⟩,(c 0).pair (c 1),?_⟩
  intro l
  have i := (t l).2
  have y : w l 2 = pair (w l 0) (w l 1) := i.2.2.2.1
  unfold respond at i
  rw [y] at i
  exact i

end
end UniversalDet.Foundations.Race
