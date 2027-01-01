import Erdos1183.CleanTinyTime

/-!
An exponential moment turns a lower bound on the total charge
of all damaged sites into an unconditional finite-law probability.
-/
namespace Erdos1183.World.Lid.Tiny
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S H : Finset ℕ} {A D U V t L : ℕ}
    {Ω : Type} [Fintype Ω] {R : Ω → Record} {μ : Law Ω} {c : ℝ}

def earned (P : World) (V : ℕ) (start fee : ℕ → ℕ) (r : Record) (x : ℕ) :=
  if ∃ u ∈ times P V (start x), r.super u x = true then fee x else 0

omit [Fintype Ω] in
theorem lower (P : World) (V : ℕ) (start fee : ℕ → ℕ) (R : Ω → Record) (z : Ω) :
    (2:ℝ)^(∑ x ∈ H, earned P V start fee (R z) x) ≤
      oldBill H (fun x => times P V (start x)) (mark R) (fun x _ => 2^fee x) z := by
  rw [← prod_pow_eq_pow_sum]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro x _
  have hn (u) (_ : u ∈ times P V (start x)) :
      0 ≤ (2:ℝ)^fee x * ind (mark R x u) z := mul_nonneg (by positivity) (ind_nn _ _)
  unfold earned
  split
  · rename_i h
    obtain ⟨u,hu,he⟩ := h
    have hm := single_le_sum hn hu
    rw [ind_of_mem (show z ∈ mark R x u from he),mul_one] at hm
    exact hm.trans (le_add_of_nonneg_left zero_le_one)
  rw [pow_zero]
  exact le_add_of_nonneg_right (sum_nonneg hn)

theorem tail (m : P.Model S A (P.B+1) D U V R μ c) (hs : H ⊆ S)
    (start fee : ℕ → ℕ)
    (hr : ∀ x ∈ H, ∀ u ≥ start x, t ≤ exacted u)
    (hd : ∀ x ∈ H, ∀ y ∈ H, |(x:ℤ)-y| < (P.book.D t:ℤ))
    (hc : c ≤ 3) (hf : ∀ x ∈ H, fee x+9 ≤ start x / 2)
    {E : Set Ω} (hh : ∀ z, 0 < μ.mass z → z ∈ E →
      H.card + L ≤ ∑ x ∈ H, earned P V start fee (R z) x) :
    μ.P E * 2^L ≤ 1 := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^H.card)
  rw [mul_one,mul_comm (μ.P E),← mul_assoc,← pow_add,Law.P,← Law.E_mul]
  refine le_trans ?_ (cost m hs start fee hr hd hc hf)
  apply E_mono_support
  intro z hz
  refine le_trans ?_ (lower P _ _ _ R z)
  by_cases he : z ∈ E
  · rw [ind_of_mem he,mul_one]
    exact pow_le_pow_right₀ (by norm_num) (hh z hz he)
  rw [ind_of_notMem he,mul_zero]
  positivity

end
end Erdos1183.World.Lid.Tiny
