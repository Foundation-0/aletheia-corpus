import Erdos1183.CorrectBounds
import Erdos1183.MomentTag

/-! Separate the low hidden digit palette from the corrected high digits.
No uniformity of the original rank distribution is required. -/
namespace Erdos1183.Terminal.Correction
open Finset
open scoped Classical
noncomputable section

variable {S : Finset ℕ} {k N : ℕ} {f g : ℕ → ℤ} {x y : ℕ} {c : ℕ → Fin k → ℤ}
    {M W : ℤ} {Q : Quad} {P : Correction S k N}


open Erdos1183.Row
variable {J I : Type*} [Fintype J] [Fintype I]
    {D : J → ℕ} {g₁ : J → ℕ → ℤ} {D₀ : I → ℕ} {g₀ : I → ℕ → ℤ}

def lowerPart (P : Correction S k N) (D : I → ℕ) (g : I → ℕ → ℤ) (x : ℕ) :=
  ∑ i, (D i:ℤ)*P.apply (g i) x

theorem weighted_sum (P : Correction S k N) (D : I → ℕ) (g : I → ℕ → ℤ) (x : ℕ) :
    P.apply (fun y => ∑ i, (D i:ℤ)*g i y) x = P.lowerPart D g x := by
  rw [total (f := fun i y => (D i:ℤ)*g i y)]
  exact sum_congr rfl (fun i _ => P.scale _ (g i) x)

theorem physical (P : Correction S k N) {a : Fin k → ℤ}
    (h : ∀ x ∈ S, (x:ℤ) = a ⬝ᵥ c x + (∑ j, (D j:ℤ)*g₁ j x) +
      (∑ i, (D₀ i:ℤ)*g₀ i x)) :
    PhysicalIdentity P (P.apply c) D g₁ (P.lowerPart D₀ g₀) := by
  have hh (x : ℕ) (hx : x ∈ S) :
      (P.d:ℤ)*x = a ⬝ᵥ P.apply c x + P.lowerPart D g₁ x + P.lowerPart D₀ g₀ x := by
    have ht := P.apply_congr (f := fun x => (x:ℤ))
      (g := fun x => a ⬝ᵥ c x + (∑ j, (D j:ℤ)*g₁ j x) +
        (∑ i, (D₀ i:ℤ)*g₀ i x)) hx h
    rw [identity,plus,plus,weighted_sum,weighted_sum,linear] at ht
    exact ht
  intro x hx y hy he
  simp only [mul_sub, sum_sub_distrib]
  rw [hh x hx,hh y hy,he]
  unfold lowerPart
  ring

theorem lower_count (P : Correction S k N) (D : I → ℕ) {r : I → ℕ}
    (h : ∀ i, ∀ x ∈ S, |g₀ i x| ≤ (r i:ℤ)) :
    (S.image (P.lowerPart D g₀)).card ≤ ∏ i, (2*N*r i+1) := by
  have hf (i : I) : Few S (P.apply (g₀ i)) (2*N*r i+1) := by
    apply few_int
    intro x hx y hy
    push_cast
    linarith only [(abs_le.mp (P.bounded (h i) x hx)).2,(abs_le.mp (P.bounded (h i) y hy)).1]
  apply Few.card
  refine (few_pi (fun i => P.apply (g₀ i)) (fun i => 2*N*r i+1) hf).of_fibers ?_
  intro x _ y _ he
  exact sum_congr rfl (fun i _ => congrArg (fun t : ℤ => (D i:ℤ)*t) (congrFun he i))

end
end Erdos1183.Terminal.Correction
