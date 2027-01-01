import Erdos1183.TerminalInterface

/-! Slotwise inputs and explicit sizes for the combined palette. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {J : Type*} [Fintype J] {S : Finset ℕ} {k N : ℕ}

/-- The only slotwise consequences used by the palette argument. -/
structure SlotInput {m : ℕ} (P : Correction S k N) (C : ℕ → Fin k → ℤ)
    (radix : ℕ) (g : ℕ → ℤ) (A : ℕ → Fin m → ℤ) (E : Finset ℤ) : Prop where
  vectors : Preserves S A
  difference : ∀ x ∈ S, ∀ y ∈ S, C x = C y → A x = A y →
    ∃ u : ℤ, u.natAbs ≤ 2*N ∧ P.apply g x - P.apply g y = u * radix
  dots : ∀ q : Quad, q.In S → C q.x = C q.y → C q.x = C q.z → C q.x = C q.t →
    (A q.y - A q.x) ⬝ᵥ (A q.z - A q.x) ∈ E

def PhysicalIdentity (P : Correction S k N) (C : ℕ → Fin k → ℤ) (D : J → ℕ)
    (g : J → ℕ → ℤ) (L : ℕ → ℤ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, C x = C y →
    (P.d : ℤ)*((x : ℤ)-y) = (∑ j, (D j : ℤ)*(P.apply (g j) x - P.apply (g j) y)) + (L x-L y)

def slotVector {m : J → ℕ} (A : ∀ j, ℕ → Fin (m j) → ℤ) (x : ℕ)
    (i : Σ j, Fin (m j)) := A i.1 x i.2

def paletteCount (N s l h dotCount : ℕ) :=
  (4*(N*s)+1) + (4*N+1)^h*(l*l) + dotCount

def paletteHeight (N s n dotHeight : ℕ) := max (max (2*(N*s)) n) dotHeight

end Erdos1183.Terminal
