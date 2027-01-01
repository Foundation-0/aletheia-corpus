import Goldberg.OpenTuple

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

open Literature.Game Literature.CodesAD
variable {v₆ : Fin 6 → Z} {p₆ : Form (Option (Fin 6))} {E₀ : Z → Prop}

def stack (D : Z) : {n : ℕ} → (Fin n → Z) → Z
  | 0,_ => natZ 0
  | _+1,u => stitch D (u 0) (stack D (Fin.tail u))

theorem stack_in (c : NameClosed D I) {u : Fin n → Z} (a : InModel I u) : stack D u ∈ I := by
  induction n with
  | zero => exact c.1 (natZ_in_omega 0)
  | succ n ih => exact c.2 _ (a 0) _ (ih (u := Fin.tail u) (fun i => a i.succ))

def fetch : ℕ → Z → Z → Z → Prop
  | 0,M,x,y => columnAt 1 M x y
  | n+1,M,x,y => ∃ z ∈ M, columnAt 2 M x z ∧ fetch n M z y

theorem fetch_code (n : ℕ) (x y : α) :
    Expressible (fun M v => fetch n M (v x) (v y)) := by
  induction n generalizing α with
  | zero => exact column_code 1 _ _
  | succ n ih =>
    simp only [fetch]
    apply Expressible.bound
    exact (column_code _ _ _).conj (ih _ _)

theorem fetch_iff (c : NameClosed D I) (t : I ⊆ M) (r : Unpacks D M I)
    {u : Fin n → Z} (a : InModel I u) (k : Fin n) (b : y ∈ M) :
    fetch k.val M (stack D u) y ↔ y = u k := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    have l : InModel I (Fin.tail u) := fun i => a i.succ
    have v := stack_in c l
    refine Fin.cases ?_ (fun j => ?_) k
    · exact (r _ (a 0) _ v _ b).1
    have e := ih l j
    constructor
    · rintro ⟨x,i,h,g⟩
      obtain rfl := (r _ (a 0) _ v _ i).2.mp h
      exact e.mp g
    intro h
    exact ⟨_,t v,(r _ (a 0) _ v _ (t v)).2.mpr rfl,e.mpr h⟩

theorem fetch_marked (c : NameClosed D I) (t : I ⊆ M) (r : Unpacks D M I)
    {u : Fin n → Z} (a : InModel I u) (k : Fin n) (b : y ∈ M) (ψ : Text) :
    fetch (k.val+1) M (markedName D ψ (stack D u)) y ↔ y = u k := by
  have l := c.1 (natZ_in_omega (serial ψ (lastIndex 6) 7))
  have v := stack_in c a
  constructor
  · rintro ⟨x,i,h,g⟩
    obtain rfl := (r _ l _ v _ i).2.mp h
    exact (fetch_iff c t r a k b).mp g
  intro h
  exact ⟨_,t v,(r _ l _ v _ (t v)).2.mpr rfl,(fetch_iff c t r a k b).mpr h⟩
end
end VerificationMaster.Goldberg
