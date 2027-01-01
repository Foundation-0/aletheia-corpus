import Foundations.RaceLow

/-! Identify the actual parent in the infinite history. A challenge
can only refer to an earlier round, and its visible letter has the
index of the parent's depth. -/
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

structure Link (M : Z) (x : Play (Letter X)) (s : State) (p t : Round) (j : Z → Z) : Prop where
  depth : t.b.i = p.b.i+1
  deck : t.r.d = p.r.d.map t.r.d.Q j
  graph : t.r.G = graphOn p.r.d.Q j
  move : Band.Move M p.r.d.Q s.s.d.Q t.r.d.Q p.a.I t.left j
  edge : Edge t.r.d.Q t.r.d.E (j p.r.t) (x p.b.i).val t.r.t

theorem Link.drop {x : Play (Letter X)} {s : State} {p t : Round} (h : Link M x s p t j)
    (u : Ready M P p.r.d) (l : X ∈ p.a.I) (i : p.r.t ∈ p.r.d.T) (q : t.r.t ∈ t.r.d.T)
    (v : playZ x ∈ M) (k : Supply C) (g : Logged C s t)
    (a : Low C x p.r.d p.r.t p.b.i A) :
    ∃ B, Low C x t.r.d t.r.t t.b.i B ∧ B ∈ j A := by
  have y := h.edge
  have e : t.r.d.E = j p.r.d.E := congrArg Deck.E h.deck
  have r : t.r.d.T = j p.r.d.T := congrArg Deck.T h.deck
  rw [e] at y
  rw [r] at q
  have z := g.oddGraph
  rw [h.graph] at z
  have eq : Low C x t.r.d t.r.t t.b.i = Low C x (p.r.d.map t.r.d.Q j) t.r.t (p.b.i+1) :=
    congrArg₂ (fun d i => Low C x d t.r.t i) h.deck h.depth
  rw [eq]
  exact a.drop u h.move v l k z g.node i q y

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
end UniversalDet.Foundations.Race
