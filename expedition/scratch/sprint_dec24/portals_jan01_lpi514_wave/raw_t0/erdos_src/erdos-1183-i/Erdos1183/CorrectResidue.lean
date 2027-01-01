import Erdos1183.CorrectLinear
import Mathlib.Data.ZMod.Basic

/-! Projection respects modular identities on the occupied support. -/
namespace Erdos1183.Terminal.Correction
open Finset
open scoped Classical
noncomputable section

variable {S : Finset ℕ} {k N : ℕ} {f g : ℕ → ℤ} {x y : ℕ} {c : ℕ → Fin k → ℤ}
    {M W : ℤ} {Q : Quad} {P : Correction S k N}

variable {b : ℕ}

theorem residue (P : Correction S k N) (hx : x ∈ S)
    (hh : ∀ y ∈ S, (f y : ZMod b) = g y) :
    ((P.apply f x : ℤ) : ZMod b) = ((P.apply g x : ℤ) : ZMod b) := by
  rw [apply_eq,apply_eq]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_sum,hh x hx]
  congr 1
  apply sum_congr rfl
  intro i _
  obtain ⟨h1,h2,h3,h4,_⟩ := P.valid i
  simp only [Quad.eval,Int.cast_add,Int.cast_sub,hh _ h1,hh _ h2,hh _ h3,hh _ h4]

theorem scaled_residue (P : Correction S k N) (hx : x ∈ S) {a : ℤ}
    (hh : ∀ y ∈ S, (f y : ZMod b) = (a : ZMod b)*g y) :
    ((P.apply f x : ℤ) : ZMod b) = (a : ZMod b)*↑(P.apply g x : ℤ) := by
  rw [← Int.cast_mul,← scale]
  exact P.residue hx (fun y hy => by rw [Int.cast_mul]; exact hh y hy)

theorem eval_scaled {a : ℤ} (hQ : Q.In S)
    (hh : ∀ y ∈ S, (f y : ZMod b) = (a : ZMod b)*g y) :
    ((Q.eval f : ℤ) : ZMod b) = (a : ZMod b)*↑(Q.eval g : ℤ) := by
  simp only [Quad.eval,Int.cast_add,Int.cast_sub,hh _ hQ.1,hh _ hQ.2.1,
    hh _ hQ.2.2.1,hh _ hQ.2.2.2.1]
  ring

end
end Erdos1183.Terminal.Correction
