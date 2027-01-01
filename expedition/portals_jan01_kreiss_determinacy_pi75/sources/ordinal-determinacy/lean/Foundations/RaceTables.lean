import Foundations.RaceSave

/-! Assemble one output table and one transition table. Both tables
are chosen before any play. On meaningful states the transition
implements the entire round, with the actual visible letter. -/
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

structure Active (M P X : Z) where
  c : State
  inside : c.pack ∈ P
  sound : Sound M P X c

structure Input (M P X : Z) (o : Op M P) where
  a : Active M P X
  x : Letter X
  ok : turn a.c.n = .second → x.val = o a.c.pack

def records (d : Base M P) (X : Z) : Stream M P (Active M P X) :=
  ⟨d,fun l => l.c.pack,fun l => l.inside⟩

def pairs (d : Base M P) (u : X ∈ P) (o : Op M P) : Stream M P (Input M P X o) :=
  ⟨d,fun l => pair l.a.c.pack l.x.val,
    fun l => d.inner.1.ordered l.a.inside (d.inner.1.trans _ u l.x.property)⟩

def Works (M P X : Z) (o f : Op M P) :=
  ∀ c : State, c.pack ∈ P → Sound M P X c →
    o c.pack ∈ X ∧ ∀ x ∈ X, (turn c.n = .second → x = o c.pack) →
      ∃ t q b, Advance M P X c t x q b ∧ f (pair c.pack x) = (c.append t x q b).pack

theorem tables (d : Base M P) (u : X ∈ P) : ∃ o f : Op M P, Works M P X o f := by
  have h : State.Read (records d X) (fun l => l.c) :=
    State.unpack (records d X).self
  obtain ⟨t,k,p⟩ := prepare h (fun l => l.sound) u
  obtain ⟨y,⟨o,r⟩,g⟩ := letters k p u
  let a := fun l : Input M P X o => l.a
  have w : Can (pairs d u o) (fun l => pair l.a.c.pack l.x.val) := (pairs d u o).self
  have i := h.fromKey a w.left
  have z := k.fromKey a w.left
  have e (l : Input M P X o) : Lower l.a.c (t l.a) l.x.val := by
    cases j : turn l.a.c.n with
    | first => exact (p l.a).all j _ l.x.property
    | second =>
      rw [l.ok j,show o l.a.c.pack = y l.a from r l.a]
      exact (g l.a).2
  obtain ⟨q,b,s,v,m⟩ := successors z (fun l => p l.a) w.right (fun l => l.x.property) e
  obtain ⟨f,j⟩ := (i.append z w.right s v).code
  refine ⟨o,f,?_⟩
  intro c x l
  let a' : Active M P X := ⟨c,x,l⟩
  refine ⟨(show o c.pack = y a' from r a').symm ▸ (g a').1,?_⟩
  intro x i b'
  let l' : Input M P X o := ⟨a',⟨x,i⟩,b'⟩
  exact ⟨t a',q l',b l',⟨p a',i,m l'⟩,j l'⟩

end
end UniversalDet.Foundations.Race
