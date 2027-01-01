import Erdos1183.CleanLidMaskLaw
import Erdos1183.CleanLidTotal

/-!
A separate cutoff and exponential price may be assigned to each
physical site. The entire range of delayed supermasks is summed
before the product over sites.
-/
namespace Erdos1183.World.Lid.Tiny
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S H : Finset ℕ} {A B D U V k t u : ℕ}
    {Ω : Type} [Fintype Ω] {R : Ω → Record} {μ : Law Ω} {c : ℝ}

def times (P : World) (V t : ℕ) := (Ico t V).filter fun u => epoch P.B u = u

theorem time_bound (P : World) (hc : c ≤ 3) (hk : k+9 ≤ t/2) :
    ∑ u ∈ times P V t, 2^k * (Real.exp c * 2 * Zrate u) ≤ 1 := by
  have ha : (∑ j ∈ times P V t, Zrate j) ≤ 4/2^(t/2) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => (Zrate_pos j).le)).trans
      (Zrate_total _ V)
  have hb : Real.exp c ≤ 2^6 := by
    refine (Real.exp_le_exp.mpr hc).trans ?_
    rw [show (3:ℝ) = ((6:ℕ):ℝ)/2 by norm_num]
    exact exp_bits _
  rw [← mul_sum,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hb (by norm_num))
    ha (sum_nonneg (fun _ _ => (Zrate_pos _).le)) (by norm_num)) (by positivity)).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,div_le_one (by positivity),
    show (2:ℝ)^6 * 2 * 4 = 2^9 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hk

variable (m : P.Model S A (P.B+1) D U V R μ c) (hs : H ⊆ S)
    (start fee : ℕ → ℕ)
    (hr : ∀ x ∈ H, ∀ u ≥ start x, t ≤ exacted u)
    (hd : ∀ x ∈ H, ∀ y ∈ H, |(x:ℤ)-y| < (P.book.D t:ℤ))

def mark (R : Ω → Record) (x u : ℕ) := {z | (R z).super u x = true}

include m hs hr hd
theorem together : Selected μ H (fun x => times P V (start x)) (mark R)
    (fun _ u => Real.exp c * 2 * Zrate u) := by
  intro I hi sel h
  have he (x) (hx : x ∈ I) : epoch P.B (sel x) = sel x := (mem_filter.mp (h x hx)).2
  refine model_masks (hi.trans hs) sel ?_ he (stamps sel ?_
    (fun _ hx _ hy => hd _ (hi hx) _ (hi hy))) m
  · intro x hx
    have hu := epoch_gt P.B (sel x)
    rw [he _ hx] at hu
    exact ⟨hu,(mem_Ico.mp (mem_filter.mp (h _ hx)).1).2⟩
  intro x hx
  rw [he _ hx]
  exact hr x (hi hx) _ (mem_Ico.mp (mem_filter.mp (h _ hx)).1).1

theorem cost (hc : c ≤ 3) (hf : ∀ x ∈ H, fee x+9 ≤ start x / 2) :
    μ.E (oldBill H (fun x => times P V (start x)) (mark R) (fun x _ => 2^fee x)) ≤ 2^H.card := by
  have hh := ((together m hs start hr hd).joint (w := fun x _ => 2^fee x)
    (fun _ _ _ _ => by positivity)).expand
  simp only [one_mul] at hh
  refine hh.trans ?_
  rw [← prod_const]
  apply prod_le_prod₀
  · intro x _
    exact add_nonneg zero_le_one (sum_nonneg fun u _ => by have := Zrate_pos u; positivity)
  intro x hx
  have hh := time_bound (V := V) P hc (hf _ hx)
  exact (add_le_add_right hh (1:ℝ)).trans_eq (by norm_num)

end
end Erdos1183.World.Lid.Tiny
