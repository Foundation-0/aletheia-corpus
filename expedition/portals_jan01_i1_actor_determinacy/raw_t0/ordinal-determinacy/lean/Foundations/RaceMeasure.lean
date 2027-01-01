import Foundations.RaceInterlace

/-! A hypothetical failure of projection gives a section rank.
Carry that rank and its ladder in the worlds along both kinds of
shift. The larger game ladder is needed only in even worlds. -/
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
variable {d : Deck} {s : Frame} {x : Play (Letter X)}

structure Scale (C : Z) (x : Play (Letter X)) (d : Deck) (S U F : Z) : Prop where
  ladder : Ladder d.Q S d.K U
  small : F ∈ S
  falls : Section.Falls d.Q omegaZ (natZ 0) d.T X (playZ x) d.E root F
  cap : S ∈ C
  table : U ∈ C
  ranks : F ∈ C

theorem root_low (t : Level omegaZ I) : root ∈ I := by
  have z := t.trans _ t.1 (natZ_in_omega 0)
  simp only [natZ,Nat.cast_zero,Ordinal.toZFSet_zero] at z
  exact t.2.2 _ z _ z

theorem Scale.move {R y : Z} (h : Scale C x d S U F) (b : Ready M P d)
    (m : Band.Move M d.Q R y I J j) (v : playZ x ∈ M) (l : X ∈ I)
    (k : Supply C) (g : graphOn d.Q j ∈ C) :
    Scale C x (d.map y j) (j S) (j U) (j F) := by
  have z := m.step
  have q := b.board.model
  have f := q.trans _ h.ladder.top h.small
  have t := m.shift.dom
  have e := z.elem
  have a := (Copy.rich e q z.model.1.trans m.shift.lo).mpr
    (show Lift.Rich y (j I) by rw [z.support]; exact m.rich)
  have p : playZ x ∈ I := a.compose m.shift.lo q b.world.closed
    (fun n => (x n).val) v (fun n => t.trans _ l (x n).property)
  exact ⟨h.ladder.image z.model.1 e,(e.mem f h.ladder.top).mp h.small,
    z.falls q m.shift.lo t b.board.tree l p b.board.edges (root_low t) f h.falls,
    k.graph e g h.ladder.top h.cap,k.graph e g h.ladder.table h.table,k.graph e g f h.ranks⟩

structure Upper (C : Z) (x : Play (Letter X)) (s : Frame) (S U F G V : Z) : Prop where
  scale : Scale C x s.d S U F
  ladder : Ladder s.d.Q G S V
  small : s.F ∈ G
  table : V ∈ C

theorem Upper.move {R y : Z} (h : Upper C x s S U F G V) (b : Ready M P s.d)
    (m : Band.Move M s.d.Q R y I J j) (v : playZ x ∈ M) (l : X ∈ I)
    (k : Supply C) (g : graphOn s.d.Q j ∈ C) :
    Upper C x (s.map y j) (j S) (j U) (j F) (j G) (j V) := by
  have e := m.step.elem
  have f := b.board.model.trans _ h.ladder.top h.small
  exact ⟨h.scale.move b m v l k g,h.ladder.image m.step.model.1 e,
    (e.mem f h.ladder.top).mp h.small,k.graph e g h.ladder.table h.table⟩

theorem Upper.push {q b : Z} (h : Upper C x s S U F G V) :
    Upper C x (s.push q b) S U F G V :=
  ⟨h.scale,h.ladder,h.small,h.table⟩

def High (C : Z) (x : Play (Letter X)) (s : Frame) (A : Z) :=
  ∃ S U F G V, Upper C x s S U F G V ∧ Rung s.d.Q G S V s.a A ∧ A ∈ C

theorem Upper.high (h : Upper C x s S U F G V) (u : On M P X n s)
    (k : Supply C) (a : s.a ∈ C) : ∃ A, High C x s A := by
  have z := h.ladder.deep.model.1.trans
  obtain ⟨A,j⟩ := h.ladder.select (snd_in z (z _ h.small u.ord)) u.play.1
  exact ⟨A,_,_,_,_,_,h,j,k.mark h.ladder h.table a j⟩

end
end UniversalDet.Foundations.Race
