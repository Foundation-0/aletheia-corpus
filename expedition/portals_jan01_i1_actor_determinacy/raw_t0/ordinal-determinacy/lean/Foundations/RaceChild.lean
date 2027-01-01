import Foundations.RaceHistory

/-! Shifting the earlier model produces a genuine child with the
prescribed upper code. The child lives over the earlier model, while
the agreement needed for the next shift is with the current model. -/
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

def FromParent (M P : Z) (s : Frame) (b : Bid) (p : Past) (x y : Z) (j : Z → Z) :=
  Motion M P p.land.d.Q s.d p.ans.I p.ans.A (pair x b.u) y j

def child (p : Past) (y : Z) (j : Z → Z) (t : Z) : Landing :=
  ⟨p.land.d.map y j,t,j p.ans.I,graphOn p.land.d.Q j⟩

def Child (d : Deck) (t x u s : Z) :=
  s ∈ d.T ∧ Edge d.Q d.E t x s ∧ AtNode d.Q omegaZ d.K d.D s u

def Route (M P : Z) (c : State) (b : Bid) (r : Landing) :=
  (b.i = 0 ∧ b.k = 0 ∧ r.d = c.s.d ∧ r.t = root ∧ r.H = b.I) ∨
    ∃ i l, Linked c b i l ∧ ∃ y j,
      FromParent M P c.s b (c.past l) (c.past i).x y j ∧
      r = child (c.past l) y j r.t ∧ Edge r.d.Q r.d.E (j (c.past l).land.t) (c.past i).x r.t

variable {c : State} {b : Bid} {i l : ℕ} {y t : Z}

theorem Linked.request (h : Linked c b i l) (u : Sound M P X c) :
    Request M P (c.past l).land.d.Q c.s.d (c.past l).ans.I (c.past l).ans.A
      (pair (c.past i).x b.u) := by
  have a := u.valid _ h.2.1
  exact ⟨a.ready.world,u.on.ready,a.ready.board.model.trans _ a.ready.board.top a.low,
    a.rich,a.same,h.2.2.2.2.2⟩

namespace FromParent
variable {s : Frame} {p : Past} {x : Z} (h : FromParent M P s b p x y j)
    (z : Stored M P s l p)
include h z

theorem top : j p.ans.I ∈ j p.land.d.K := by
  have m := z.ready.board
  exact (h.move.step.elem.mem (m.model.trans _ m.top z.low) m.top).mp z.low

theorem ready : Ready M P (p.land.d.map y j) :=
  z.ready.image h.dst h.move.step.elem

theorem input :
    x ∈ j p.land.d.K ∧ b.u ∈ j p.land.d.K ∧ b.I ∈ j p.ans.I := by
  have a := h.move.rich.level.trans
  have k := (h.ready z).board.cut.trans
  have v := h.sub h.point
  have u := snd_in a v
  exact ⟨k _ (h.top z) (fst_in a v),k _ (h.top z) u,fst_in a u⟩

theorem exists_child :
    ∃ t, Child (p.land.d.map y j) (j p.land.t) x b.u t := by
  have r := z.ready.board.next h.dst.model.1 h.move.step.elem z.node z.arg z.decode
  obtain ⟨a,e,_⟩ := h.input z
  obtain ⟨t,o,k⟩ := r _ a _ e h.point
  exact ⟨t,o,k⟩

theorem land (t' : Child (p.land.d.map y j) (j p.land.t) x b.u t) :
    Landed M P s b (child p y j t) := by
  have i := (h.input z).2.2
  have m := h.move.shift
  exact ⟨h.ready z,t'.1,t'.2.2,h.top z,.inr i,
    common m.host.1 m.target.1 m.hi m.bound m.cod h.move.rich i⟩

end FromParent

end
end UniversalDet.Foundations.Race
