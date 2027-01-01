import Foundations.RaceChild

/-! Fetch the requested parent and visible letter from the stored
finite history. Shifted data are read from the actual shift graph. -/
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
variable {d : Stream M P Λ} {f : Λ → Deck} {s : Λ → Frame} {c : Λ → State}
  {b : Λ → Bid} {y : Λ → Z} {g : Λ → Z → Z} {p : Λ → Past} {i l : Λ → ℕ}

theorem Deck.Read.image (r : Deck.Read d f) (u : ∀ a, Ready M P (f a))
    (a : Can d y) (h : Can d (fun a => graphOn (f a).Q (g a))) :
    Deck.Read d (fun l => (f l).map (y l) (g l)) :=
  ⟨a,h.image r.top (fun l => (u l).board.top),h.image r.tree (fun l => (u l).board.tree),
    h.image r.edges (fun l => (u l).board.edges),h.image r.rows (fun l => (u l).board.rows),
    h.image r.moves (fun l => (u l).board.moves)⟩

theorem Frame.Read.image {n : Λ → ℕ} (r : Frame.Read d s) (u : ∀ l, On M P X (n l) (s l))
    (a : Can d y) (h : Can d (fun l => graphOn (s l).d.Q (g l))) :
    Frame.Read d (fun l => (s l).map (y l) (g l)) :=
  ⟨r.deck.image (fun l => (u l).ready) a h,h.image r.board (fun l => (u l).board),
    h.image r.ranks (fun l => (u l).ranks),h.image r.pos (fun l => (u l).position),
    h.image r.ord (fun l => (u l).rank)⟩

structure Past.Read (d : Stream M P Λ) (p : Λ → Past) : Prop where
  land : Landing.Read d (fun l => (p l).land)
  ans : Can d (fun l => (p l).ans.w)
  bid : Bid.Read d (fun l => (p l).bid)
  letter : Can d (fun l => (p l).x)
  low : Can d (fun l => (p l).I)
  graph : Can d (fun l => (p l).G)

theorem Past.unpack (h : Can d (fun l => (p l).pack)) : Past.Read d p := by
  unfold Past.pack at h
  exact ⟨Landing.unpack h.left.left,h.left.right,Bid.unpack h.right.left.left,h.right.left.right,
    h.right.right.left,h.right.right.right⟩

theorem Past.Read.code (h : Past.Read d p) : Can d (fun l => (p l).pack) :=
  (h.land.code.pair h.ans).pair ((h.bid.code.pair h.letter).pair (h.low.pair h.graph))

structure State.Read (d : Stream M P Λ) (c : Λ → State) : Prop where
  frame : Frame.Read d (fun l => (c l).s)
  count : Can d (fun l => natZ (c l).n)
  cache : Can d (fun l => (c l).cache)

theorem State.unpack (h : Can d (fun l => (c l).pack)) : State.Read d c := by
  unfold State.pack at h
  exact ⟨Frame.unpack h.left,h.right.left,h.right.right⟩

theorem State.Read.code (h : State.Read d c) : Can d (fun l => (c l).pack) :=
  h.frame.code.pair (h.count.pair h.cache)

theorem State.Read.look (r : State.Read d c) (u : ∀ a, Sound M P X (c a))
    (v : Can d (fun a => natZ (i a))) (k : ∀ a, i a < (c a).n) :
    Past.Read d (fun a => (c a).past (i a)) :=
  Past.unpack (r.cache.read v (fun a => (u a).unique) (fun a => (u a).save _ (k a)))

theorem fetch (r : State.Read d c) (v : Bid.Read d b) (u : ∀ a, Sound M P X (c a))
    (h : ∀ a, Linked (c a) (b a) (i a) (l a)) :
    Past.Read d (fun a => (c a).past (l a)) ∧ Can d (fun a => ((c a).past (i a)).x) := by
  have x : Can d (fun a => natZ (i a + 1)) := v.depth.change fun a => congrArg _ (h a).2.2.1
  have y : Can d (fun a => natZ (l a + 1)) := v.parent.change fun a => congrArg _ (h a).2.2.2.1
  exact ⟨r.look u y.prev (fun a => (h a).2.1),
    (r.look u x.prev (fun a => (h a).1.trans_lt (h a).2.1)).letter⟩

end
end UniversalDet.Foundations.Race
