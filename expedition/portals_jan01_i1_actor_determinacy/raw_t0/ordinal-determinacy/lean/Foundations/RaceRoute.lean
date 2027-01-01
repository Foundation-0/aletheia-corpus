import Foundations.RaceLookup

/-! Follow a link by a computed shift and a query in its target.
A root request simply keeps the current world. -/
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

def search : Batch (Fin 8) 1 := fun W v w =>
  w 0 ∈ v 2 ∧ Edge W (v 3) (v 5) (v 6) (w 0) ∧ AtNode W (v 0) (v 1) (v 4) (w 0) (v 7)

theorem search_code : Block.Code search := by
  intro β f g
  unfold search
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj (by unfold Edge; firstOrder)
  apply at_code

variable {d : Stream M P Λ} {c : Λ → State} {b : Λ → Bid} {l i : Λ → ℕ}
  {p : Λ → Past} {x y : Λ → Z} {g : Λ → Z → Z}

theorem search_child (v : Bid.Read d b) (r : Past.Read d p) (cx : Can d x)
    (cy : Can d y) (cg : Can d (fun a => graphOn (p a).land.d.Q (g a)))
    (h : ∀ a, Stored M P (c a).s (l a) (p a))
    (e : ∀ a, FromParent M P (c a).s (b a) (p a) (x a) (y a) (g a)) :
    ∃ t : Λ → Z, Landing.Read d (fun a => child (p a) (y a) (g a) (t a)) ∧
      ∀ a, Child ((p a).land.d.map (y a) (g a)) (g a (p a).land.t) (x a) (b a).u (t a) := by
  have z := r.land.deck.image (fun a => (h a).ready) cy cg
  let f := fun a => ![omegaZ,g a (p a).land.d.K,g a (p a).land.d.T,g a (p a).land.d.E,
    g a (p a).land.d.D,g a (p a).land.t,x a,(b a).u]
  obtain ⟨w,t,u⟩ := query (v := f) cy (by
    intro n; fin_cases n
    exact d.lit d.base.inner.1.omega_mem; exact z.top; exact z.tree; exact z.edges; exact z.rows
    · exact cg.image r.land.node (fun a =>
        (h a).ready.board.model.trans _ (h a).ready.board.tree (h a).node)
    exact cx; exact v.low.pair v.arg) search_code (fun a => (e a).dst.model.1.trans) (by
      intro a n
      have k := h a
      have j := e a
      have m := j.dst.model.1
      have o := (j.ready k).board
      fin_cases n
      exact m.omega_mem; exact o.top; exact o.tree; exact o.edges; exact o.rows
      exact j.move.step.elem.maps (k.ready.board.model.trans _ k.ready.board.tree k.node)
      exact m.trans _ o.top (j.input k).1; exact m.trans _ o.top (j.input k).2.1) (by
        intro a
        obtain ⟨s,h'⟩ := (e a).exists_child (h a)
        exact ⟨fun _ => s,fun _ => (e a).dst.model.1.trans _ ((e a).ready (h a)).board.tree h'.1,h'⟩)
  have k : Can d (fun a => (p a).ans.I) := by
    have q := r.ans
    unfold Answer.w at q
    exact q.left
  exact ⟨fun a => w a 0,⟨z,t 0,cg.image k (fun a =>
    (h a).ready.board.model.trans _ (h a).ready.board.top (h a).low),cg⟩,fun a => (u a).2⟩

theorem linked_land (r : State.Read d c) (v : Bid.Read d b) (u : ∀ a, Sound M P X (c a))
    (h : ∀ a, Linked (c a) (b a) (i a) (l a)) :
    ∃ t : Λ → Landing, Landing.Read d t ∧ ∀ a,
      Landed M P (c a).s (b a) (t a) ∧ Route M P (c a) (b a) (t a) := by
  obtain ⟨p,x⟩ := fetch r v u h
  have w := p.ans
  unfold Answer.w at w
  obtain ⟨y,g,cy,cg,e⟩ := shift p.land.deck.model r.frame.deck.top w.left w.right
    (x.pair (v.low.pair v.arg)) (fun a => (h a).request (u a))
  have z := fun a => (u a).valid _ (h a).2.1
  obtain ⟨t,q,j⟩ := search_child (c := c) v p x cy cg z e
  refine ⟨_,q,fun a => ⟨FromParent.land (e a) (z a) (j a),.inr ?_⟩⟩
  exact ⟨_,_,h a,_,_,e a,rfl,(j a).2.1⟩

end
end UniversalDet.Foundations.Race
