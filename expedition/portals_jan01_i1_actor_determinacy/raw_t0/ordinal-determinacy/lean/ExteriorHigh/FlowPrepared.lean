import ExteriorHigh.FlowRoute

/-! Prepare the response and the even embedding before any visible input. The move is legal for every letter. -/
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

theorem all : ∀ x ∈ X, Down t.y omegaZ (t.j c.s.d.K)
    (t.j c.s.B) (t.j c.s.F) (t.j c.s.p) (t.j c.s.a) t.bid.v t.a.w x :=
  (h.options _ h.member h.reply).2

end Prepared

variable {d : Stream M P Λ} {c : Λ → State}
theorem prepare (z : State.Read d c) (u : ∀ l, Sound M P X (c l)) (x : X ∈ P) :
    ∃ t : Λ → Round, Round.Read d c t ∧ ∀ l, Prepared M P X (c l) (t l) := by
  obtain ⟨b,v,h⟩ := choose_bid z.frame x (fun l => (u l).on)
  obtain ⟨r,a,y,g,k,w,cy,cg,e⟩ := Flow.round z v u h
  refine ⟨fun l => ⟨b l,r l,a l,y l,g l⟩,
    ⟨frame_image z.frame (fun l => (u l).on) cy cg,?_,w,k,v.low,cg⟩,
    fun l => ⟨u l,h l,(e l).1,(e l).2.1,(e l).2.2.1,(e l).2.2.2⟩⟩
  exact ⟨v.depth,v.parent,cg.image v.low (fun l =>
    (u l).on.model.trans _ (u l).on.ready.board.top (h l).low),cg.image v.arg (fun l =>
      (u l).on.model.trans _ (u l).on.ready.board.top (h l).arg)⟩

end
end UniversalDet.ExteriorHigh.Flow
