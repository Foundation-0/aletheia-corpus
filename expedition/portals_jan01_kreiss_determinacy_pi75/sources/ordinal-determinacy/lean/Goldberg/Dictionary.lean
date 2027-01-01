import Goldberg.Individual

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

open Foundations Construct
variable {α β : Type} {f : Z → Z} {d' : α → Z}

variable {φ : Form (Fin 2)} {T' : Z}

structure Dictionary where
  base : Z
  top : Z
  extent : Z
  list : Z
  parameter : Z → Z
  naming : Z → Form (Option (Fin 6))

def contextOf (d : Dictionary) (z : Z) (g : Z → Z) (x : Z) : Fin 6 → Z :=
  ![g d.base,z,g d.top,g d.extent,g d.list,d.parameter x]

structure Reading (φ : Form (Fin 2)) (z : Z) (d : Dictionary) (M B : Z) (g : Z → Z) : Prop where
  seed : d.base ∈ B
  high : d.top ∈ B
  domain : d.extent ∈ B
  history : d.list ∈ B
  first : Origin φ M (g d.base) z (g d.top) (g d.extent) (g d.list)
  numbers : omegaZ ∈ g d.base
  reals : ∀ r ∈ g d.base, r ⊆ omegaZ
  inside : ∀ x ∈ B, d.parameter x ∈ g d.base
  onto : ∀ r ∈ g d.base, ∃ x ∈ B, d.parameter x = r
  define : ∀ x ∈ B, NamesOne M (d.naming x) (contextOf d z g x) (g x)

variable {dd : Dictionary} {g : Z → Z}

theorem Reading.unique (a : Reading φ z dd M B f) (b : Reading φ z dd N B g) :
    M = N ∧ ∀ x ∈ B, f x = g x := by
  have h : f dd.base = g dd.base := by
    ext r
    constructor
    · intro i
      obtain ⟨x,l,rfl⟩ := a.onto _ i
      exact b.inside _ l
    intro i
    obtain ⟨x,l,rfl⟩ := b.onto _ i
    exact a.inside _ l
  have q := a.first
  rw [h] at q
  obtain ⟨k,l,v,rfl⟩ := q.identical b.first
  refine ⟨rfl,?_⟩
  intro x e
  have t := a.define _ e
  unfold contextOf at t
  rw [h,k,l,v] at t
  exact t.identical (b.define _ e)

theorem Reading.transfers (a : Reading φ z dd M B f) (ps : Passage M N g)
    (b : x ∈ B) : NamesOne N (dd.naming x) (contextOf dd z (g ∘ f) x) (g (f x)) := by
  have q := a.first
  have e := q.trans _ q.seed a.numbers
  have t := ps.real e (q.trans _ q.seed q.input) (a.reals _ q.input)
  have w := a.inside _ b
  have p := ps.real e (q.trans _ q.seed w) (a.reals _ w)
  have r : g ∘ contextOf dd z f x = contextOf dd z (g ∘ f) x := by
    funext i
    fin_cases i <;> first | rfl | exact t | exact p
  rw [←r]
  exact ps.preserves_name (a.define _ b)

end
end VerificationMaster.Goldberg
