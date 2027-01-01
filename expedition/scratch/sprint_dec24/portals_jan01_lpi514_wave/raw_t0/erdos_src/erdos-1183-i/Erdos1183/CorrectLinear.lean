import Erdos1183.TerminalSlotInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The correction operator on integer observables. -/
namespace Erdos1183.Terminal.Correction
open Finset
open scoped Classical
noncomputable section

variable {S : Finset ℕ} {k N : ℕ} {f g : ℕ → ℤ} {x y : ℕ} {c : ℕ → Fin k → ℤ}
    {M W : ℤ} {Q : Quad} {P : Correction S k N}


theorem cost_int (P : Correction S k N) (hx : x ∈ S) :
    (P.d : ℤ)+4*(∑ i, |P.coeff x i|) ≤ N := by
  simp only [← Int.natCast_natAbs,← Nat.cast_sum]
  exact_mod_cast P.cost x hx

theorem d_le (P : Correction S k N) (hx : x ∈ S) : P.d ≤ N := by
  have := P.cost x hx
  omega

theorem apply_eq (P : Correction S k N) (f : ℕ → ℤ) (x : ℕ) :
    P.apply f x = P.d*f x - ∑ i, P.coeff x i * (P.rel i).eval f := by
  simp [apply]

theorem apply_congr (P : Correction S k N) (hx : x ∈ S)
    (he : ∀ x ∈ S, f x = g x) : P.apply f x = P.apply g x := by
  rw [apply_eq,apply_eq,he x hx]
  congr 1
  apply sum_congr rfl
  intro i _
  obtain ⟨h1,h2,h3,h4,_⟩ := P.valid i
  rw [Quad.eval,he _ h1,he _ h2,he _ h3,he _ h4,Quad.eval]

theorem plus (P : Correction S k N) (f g : ℕ → ℤ) (x : ℕ) :
    P.apply (fun x => f x + g x) x = P.apply f x + P.apply g x := by
  rw [apply_eq,apply_eq,apply_eq]
  have hh (i : Fin k) : (P.rel i).eval (fun x => f x + g x) =
      (P.rel i).eval f + (P.rel i).eval g := by unfold Quad.eval; ring
  simp only [hh,mul_add,sum_add_distrib]
  ring

theorem minus (P : Correction S k N) (f g : ℕ → ℤ) (x : ℕ) :
    P.apply (fun x => f x - g x) x = P.apply f x - P.apply g x := by
  rw [apply_eq,apply_eq,apply_eq]
  have hh (i : Fin k) : (P.rel i).eval (fun x => f x - g x) =
      (P.rel i).eval f - (P.rel i).eval g := by unfold Quad.eval; ring
  simp only [hh,mul_sub,sum_sub_distrib]
  ring

theorem scale (P : Correction S k N) (a : ℤ) (f : ℕ → ℤ) (x : ℕ) :
    P.apply (fun x => a*f x) x = a*P.apply f x := by
  rw [apply_eq,apply_eq,mul_sub,mul_left_comm (P.d:ℤ),mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold Quad.eval
  ring

theorem total {ι : Type*} [Fintype ι] (P : Correction S k N) (f : ι → ℕ → ℤ) (x : ℕ) :
    P.apply (fun x => ∑ j, f j x) x = ∑ j, P.apply (f j) x := by
  simp only [apply_eq,Quad.eval,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin k))),sum_sub_distrib]

theorem at_coord {ι : Type*} (P : Correction S k N) (v : ℕ → ι → ℤ) (j : ι) (x : ℕ) :
    P.apply (fun x => v x j) x = P.apply v x j := by
  simp [apply,Quad.eval,Finset.sum_apply]

theorem linear (P : Correction S k N) (c : ℕ → Fin k → ℤ) (a : Fin k → ℤ) (x : ℕ) :
    P.apply (fun y => a ⬝ᵥ c y) x = a ⬝ᵥ P.apply c x := by
  unfold dotProduct
  rw [total (f := fun i y => a i*c y i)]
  apply sum_congr rfl
  intro i _
  rw [scale,at_coord]

theorem identity (P : Correction S k N) (x : ℕ) :
    P.apply (fun y => (y:ℤ)) x = P.d*(x:ℤ) := by
  rw [apply_eq]
  have h (i : Fin k) : (P.rel i).eval (fun y => (y:ℤ)) = 0 := by
    dsimp only [Quad.eval]
    apply sub_eq_zero.mpr
    exact_mod_cast (P.valid i).2.2.2.2
  simp [h]

end
end Erdos1183.Terminal.Correction
