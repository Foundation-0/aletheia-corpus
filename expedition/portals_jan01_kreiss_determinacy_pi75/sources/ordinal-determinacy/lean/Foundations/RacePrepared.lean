import Foundations.RaceRound

/-! A round prepared before seeing the visible letter. The original
rank is moved and every legal continuation lowers the moved rank. -/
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

structure Round where
  b : Bid
  r : Landing
  a : Answer
  y : Z
  j : Z → Z

def Round.frame (t : Round) (c : State) := c.s.map t.y t.j
def Round.bid (t : Round) : Bid := ⟨t.b.i,t.b.k,t.j t.b.I,t.j t.b.A⟩
def Round.past (t : Round) (c : State) (x : Z) : Past :=
  ⟨t.r,t.a,t.bid,x,t.b.I,graphOn c.s.d.Q t.j⟩

structure Prepared (M P X : Z) (c : State) (t : Round) : Prop where
  src : Sound M P X c
  chosen : Chosen X c.s t.b
  landed : Landed M P c.s t.b t.r
  route : Route M P c t.b t.r
  ans : Answered t.b t.r t.a
  action : Motion M P c.s.d.Q t.r.d t.b.I t.b.A t.a.w t.y t.j

namespace Prepared
variable {c : State} {t : Round} (h : Prepared M P X c t)
include h

theorem fixed : t.j X = X := h.action.move.step.fixes _ h.chosen.letter

theorem target : On M P X c.n (t.frame c) :=
  h.src.on.image h.action.dst h.action.move.step.elem h.fixed

theorem proposal : t.j t.b.v = t.bid.v :=
  h.src.on.proposal h.action.dst h.action.move.step.elem h.chosen

theorem reply : Response (t.frame c).d.K t.bid.v t.a.w := by
  have m := h.src.on
  have e := h.action.move.step.elem
  have z := m.ready.board.top
  exact (response_iff h.target.cut _ _
    ((e.mem (m.model.trans _ z h.chosen.low) z).mp h.chosen.low)
    ((e.mem (m.model.trans _ z h.chosen.arg) z).mp h.chosen.arg)).mpr h.action.point

theorem member : t.a.w ∈ (t.frame c).d.K := by
  obtain ⟨_,_,_,_,_,_,_,i,_,_,r⟩ := h.reply
  exact h.target.cut.trans _ i r

theorem options : Options t.y omegaZ (natZ 0) (t.j c.s.d.K) X (t.j c.s.B)
    (t.j c.s.F) (t.j c.s.p) (t.j c.s.a) t.bid.v := by
  have y := h.src.on.options h.action.dst h.action.move.step.elem h.fixed h.chosen
  rwa [h.proposal] at y

theorem lower : ∃ x ∈ X, Down t.y omegaZ (t.j c.s.d.K) (t.j c.s.B) (t.j c.s.F)
    (t.j c.s.p) (t.j c.s.a) t.bid.v t.a.w x :=
  (h.options _ h.member h.reply).1

theorem all (f : turn c.n = .first) : ∀ x ∈ X, Down t.y omegaZ (t.j c.s.d.K)
    (t.j c.s.B) (t.j c.s.F) (t.j c.s.p) (t.j c.s.a) t.bid.v t.a.w x :=
  (h.options _ h.member h.reply).2 _ (natZ_in_omega c.n) h.target.len
    ((Weak.own_iff h.action.dst.model.1 _).mpr f)

end Prepared

structure Round.Read (d : Stream M P Λ) (c : Λ → State) (t : Λ → Round) : Prop where
  frame : Frame.Read d (fun l => (t l).frame (c l))
  bid : Bid.Read d (fun l => (t l).bid)
  ans : Can d (fun l => (t l).a.w)
  land : Landing.Read d (fun l => (t l).r)
  low : Can d (fun l => (t l).b.I)
  graph : Can d (fun l => graphOn (c l).s.d.Q (t l).j)

variable {d : Stream M P Λ} {c : Λ → State}
theorem prepare (z : State.Read d c) (u : ∀ l, Sound M P X (c l)) (x : X ∈ P) :
    ∃ t : Λ → Round, Round.Read d c t ∧ ∀ l, Prepared M P X (c l) (t l) := by
  obtain ⟨b,v,h⟩ := choose_bid z.frame x (fun l => (u l).on)
  obtain ⟨r,a,y,g,k,w,cy,cg,e⟩ := Race.round z v u h
  refine ⟨fun l => ⟨b l,r l,a l,y l,g l⟩,
    ⟨z.frame.image (fun l => (u l).on) cy cg,?_,w,k,v.low,cg⟩,
    fun l => ⟨u l,h l,(e l).1,(e l).2.1,(e l).2.2.1,(e l).2.2.2⟩⟩
  exact ⟨v.depth,v.parent,cg.image v.low (fun l =>
    (u l).on.model.trans _ (u l).on.ready.board.top (h l).low),cg.image v.arg (fun l =>
      (u l).on.model.trans _ (u l).on.ready.board.top (h l).arg)⟩

end
end UniversalDet.Foundations.Race
