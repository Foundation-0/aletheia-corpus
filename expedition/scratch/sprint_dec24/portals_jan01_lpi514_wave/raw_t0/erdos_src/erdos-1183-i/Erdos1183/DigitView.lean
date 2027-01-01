import Erdos1183.Isolated
import Erdos1183.CorrectResidue
import Erdos1183.DotPalette

/-! The physical data of a first trajectory match, and its projection. -/
namespace Erdos1183.Terminal.Correction
open Finset
open scoped Classical
noncomputable section

variable {S : Finset ℕ} {k N : ℕ} {f g : ℕ → ℤ} {x y : ℕ} {c : ℕ → Fin k → ℤ}
    {M W : ℤ} {Q : Quad} {P : Correction S k N}

open Erdos1183.Row Erdos1183.Slot Erdos1183.Metric
variable {m D : ℕ} {p : Fin m → ℕ} {b : Choice p} {L B E : ℤ}


def level (D x : ℕ) : ℤ := (x:ℤ)/(D:ℤ)

structure View (S : Finset ℕ) (c : ℕ → Fin k → ℤ) (D : ℕ) (g : ℕ → ℤ)
    (b : Choice p) (L E : ℤ) where
  v : ℕ → Fin m → ℤ
  ref : Fin k → ℤ
  err : ℕ → ℤ
  prime : ∀ i, (p i).Prime
  hd : 0 < D
  epos : 0 ≤ E
  small : ∀ x ∈ S, ∀ i, |v x i| ≤ L
  residue : ∀ x ∈ S, Represents b (v x) (g x)
  close : ∀ x ∈ S, |err x| ≤ E
  matched : ∀ x ∈ S, (g x : ZMod (radix p)) =
    ((level D x + err x - ref ⬝ᵥ c x : ℤ) : ZMod (radix p))

namespace View
variable (V : View S c D g b L E) (P : Correction S k N)

def residual (x : ℕ) := P.apply (fun y => level D y + V.err y) x - P.d*level D x

theorem residual_bound (x : ℕ) (hx : x ∈ S) :
    |V.residual P x| ≤ (N:ℤ)*(E+1) := by
  have hd : (0:ℤ) < D := by exact_mod_cast V.hd
  have h : ∀ i, |(P.rel i).eval (level D)| ≤ 4*1 := by
    intro i
    exact (eval_floor hd (P.valid i)).trans (by decide)
  have he := P.error_bound hx zero_le_one h
  have hu := P.bounded V.close x hx
  rw [residual,plus,abs_le]
  rw [abs_le] at he hu
  constructor <;> linarith only [he.1,he.2,hu.1,hu.2,Int.natCast_nonneg P.d]

theorem corrected (x : ℕ) (hx : x ∈ S) :
    ((P.apply g x : ℤ) : ZMod (radix p)) =
      ((-(V.ref ⬝ᵥ P.apply c x) + (P.d*level D x + V.residual P x) : ℤ) : ZMod (radix p)) := by
  have hu := P.residue (f := g) (g := fun y => level D y + V.err y - V.ref ⬝ᵥ c y) hx V.matched
  rw [hu,minus,linear,residual]
  congr 1
  ring

theorem corrected_repr (x : ℕ) (hx : x ∈ S) :
    Represents b (P.apply V.v x) (P.apply g x) := by
  intro i
  have : NeZero (p i) := ⟨(V.prime i).ne_zero⟩
  have hh (z : ℕ) (hz : z ∈ S) :
      (V.v z i : ZMod (p i)) = (amp b i : ZMod (p i))*g z := by
    rw [V.residue z hz i,amp,coord]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have h := P.scaled_residue (f := fun y => V.v y i) hx hh
  rw [at_coord,amp] at h
  push_cast at h
  rw [ZMod.natCast_zmod_val] at h
  exact h

end View
end
end Erdos1183.Terminal.Correction
