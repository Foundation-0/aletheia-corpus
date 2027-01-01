import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Factorial.Basic

/-! Physical arithmetic interface for MODULAR and TRAJECTORY.
A quadruple is ordered by the sites x, y=x+v, z=x+w, t=x+v+w.
The two increments v and w may be signed. Repetitions are allowed. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

structure Quad where
  x : ℕ
  y : ℕ
  z : ℕ
  t : ℕ
deriving DecidableEq

def Quad.In (q : Quad) (S : Finset ℕ) : Prop :=
  q.x ∈ S ∧ q.y ∈ S ∧ q.z ∈ S ∧ q.t ∈ S ∧ q.x + q.t = q.y + q.z

variable {G : Type*} [AddCommGroup G]

def Quad.eval (q : Quad) (f : ℕ → G) : G := f q.x + f q.t - (f q.y + f q.z)

def Preserves (S : Finset ℕ) (f : ℕ → G) : Prop :=
  ∀ q : Quad, q.In S → q.eval f = 0

def projectionCost (k s : ℕ) : ℕ := (1+4*k)*(k.factorial*(4*s+1)^k)

structure Correction (S : Finset ℕ) (k N : ℕ) where
  d : ℕ
  rel : Fin k → Quad
  coeff : ℕ → Fin k → ℤ
  pos : 0 < d
  valid : ∀ i, (rel i).In S
  cost : ∀ x ∈ S, d + 4*(∑ i, (coeff x i).natAbs) ≤ N

variable {S : Finset ℕ} {k N : ℕ}

def Correction.apply (P : Correction S k N) (f : ℕ → G) (x : ℕ) : G :=
  (P.d : ℤ) • f x - ∑ i, (P.coeff x i) • (P.rel i).eval f

/-- The finite palette on actual ranks. The final dot product may be
the sum of separate slotwise palettes, allowing arbitrary slot types. -/
structure Palette {ι : Type*} [Fintype ι] (S : Finset ℕ)
    (C : ℕ → Fin k → ℤ) (A : ℕ → ι → ℤ) (E : Finset ℤ) : Prop where
  colors : Preserves S C
  vectors : Preserves S A
  cDiff : ∀ x ∈ S, ∀ y ∈ S, ∀ i, C x i - C y i ∈ E
  physical : ∀ x ∈ S, ∀ y ∈ S, C x = C y → A x = A y → (x : ℤ) - y ∈ E
  dots : ∀ q : Quad, q.In S → C q.x = C q.y → C q.x = C q.z → C q.x = C q.t →
    (A q.y - A q.x) ⬝ᵥ (A q.z - A q.x) ∈ E

end Erdos1183.Terminal
