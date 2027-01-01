import Foundations.RaceState

/-! Uniformly select a challenge from an encoded position. -/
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
variable {d : Stream M P Λ} {s : Λ → Frame} {b : Λ → Bid} {r : Λ → Deck} {m : Λ → ℕ}

structure Deck.Read (d : Stream M P Λ) (r : Λ → Deck) : Prop where
  model : Can d (fun l => (r l).Q)
  top : Can d (fun l => (r l).K)
  tree : Can d (fun l => (r l).T)
  edges : Can d (fun l => (r l).E)
  rows : Can d (fun l => (r l).D)
  moves : Can d (fun l => (r l).R)

theorem Deck.unpack (h : Can d (fun l => (r l).pack)) : Deck.Read d r := by
  unfold Deck.pack at h
  exact ⟨h.left.left,h.left.right.left,h.left.right.right,h.right.left,
    h.right.right.left,h.right.right.right⟩

theorem Deck.Read.code (h : Deck.Read d r) : Can d (fun l => (r l).pack) :=
  (h.model.pair (h.top.pair h.tree)).pair (h.edges.pair (h.rows.pair h.moves))

structure Frame.Read (d : Stream M P Λ) (s : Λ → Frame) : Prop where
  deck : Deck.Read d (fun l => (s l).d)
  board : Can d (fun l => (s l).B)
  ranks : Can d (fun l => (s l).F)
  pos : Can d (fun l => (s l).p)
  ord : Can d (fun l => (s l).a)

theorem Frame.unpack (h : Can d (fun l => (s l).pack)) : Frame.Read d s := by
  unfold Frame.pack at h
  exact ⟨Deck.unpack h.left,h.right.left.left,h.right.left.right,
    h.right.right.left,h.right.right.right⟩

theorem Frame.Read.code (h : Frame.Read d s) : Can d (fun l => (s l).pack) :=
  h.deck.code.pair ((h.board.pair h.ranks).pair (h.pos.pair h.ord))

structure Bid.Read (d : Stream M P Λ) (b : Λ → Bid) : Prop where
  depth : Can d (fun l => natZ (b l).i)
  parent : Can d (fun l => natZ (b l).k)
  low : Can d (fun l => (b l).I)
  arg : Can d (fun l => (b l).A)

theorem Bid.unpack (h : Can d (fun l => (b l).v)) : Bid.Read d b := by
  unfold Bid.v proposal at h
  exact ⟨h.left.left,h.left.right,h.right.left,h.right.right⟩

theorem Bid.Read.code (h : Bid.Read d b) : Can d (fun l => (b l).v) :=
  (h.depth.pair h.parent).pair (h.low.pair h.arg)

def opening : Batch (Fin 10) 1 := fun W v w =>
  Challenge W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (w 0)

theorem opening_code : Block.Code opening := fun i j =>
  challenge_code (i 0) (i 1) (i 2) (i 3) (i 4) (i 5) (i 6) (i 7) (i 8) (i 9) (j 0)

theorem choose_bid (v : Frame.Read d s) (x : X ∈ P) (h : ∀ l, On M P X (m l) (s l)) :
    ∃ b : Λ → Bid, Bid.Read d b ∧ ∀ l, Chosen X (s l) (b l) := by
  let f := fun l => ![omegaZ,natZ 0,(s l).d.K,X,(s l).d.D,(s l).d.R,
    (s l).B,(s l).F,(s l).p,(s l).a]
  obtain ⟨w,c,t⟩ := query (v := f) v.deck.model (by
    intro i; fin_cases i
    exact d.lit d.base.inner.1.omega_mem; exact d.num 0; exact v.deck.top
    exact d.lit x; exact v.deck.rows; exact v.deck.moves; exact v.board; exact v.ranks
    exact v.pos; exact v.ord) opening_code (fun l => (h l).model.trans) (by
      intro l i
      have a := h l
      fin_cases i
      exact a.model.omega_mem; exact natZ_mem a.model 0; exact a.ready.board.top
      exact a.visible; exact a.ready.board.rows; exact a.ready.board.moves
      exact a.board; exact a.ranks; exact a.position; exact a.rank) (by
        intro l
        obtain ⟨z,i,g⟩ := (h l).play.2
        exact ⟨fun _ => z,fun _ => (h l).model.trans _ (h l).ready.board.top i,g⟩)
  choose b e y using fun l => (h l).parse (v := w l 0) (t l).2
  exact ⟨b,Bid.unpack ((c 0).change e),y⟩

end
end UniversalDet.Foundations.Race
