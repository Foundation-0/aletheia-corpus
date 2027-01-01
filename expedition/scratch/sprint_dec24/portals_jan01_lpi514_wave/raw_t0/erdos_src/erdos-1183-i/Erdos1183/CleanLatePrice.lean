import Erdos1183.CleanLateWidth
import Erdos1183.CleanFreshFee

/-!
A late erasure is charged against its nominal prefix admission, with
the earlier Y contribution restored by selected-site averaging. This
file bounds the sum before that earlier comparison is inflated.
-/
namespace Erdos1183.Near.Schedule
open Finset
noncomputable section

variable {J i t h s : ℕ} {R R' : ℝ}

theorem height_power (t n : ℕ) : (t:ℝ)^n ≤ 2^(n*digits t) := by
  have h : (t:ℝ) ≤ 2^digits t := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
  rw [mul_comm,pow_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h n

namespace Scale
variable (v : Scale J i s R)
include v

theorem late_price (ht : i+live i < t) (hu : t ≤ i^2) (hh : group i ≤ h)
    (hr : 0 ≤ R') (hg : R' ≤ R*2^(1+(t-i)/64)) :
    (s:ℝ) * density R' t h * (i^3*256) ≤ R := by
  have h₀ := v.pos
  have h₁ := v.large.sixteen.trans (show i ≤ t by omega)
  have h₂ := v.large.late_bits ht hu hh
  have h₃ : 0 ≤ inflate t h := zero_le_one.trans (inflate_ge h₁ _)
  have h₄ : (i:ℝ)^3*256 ≤ 2^(3*digits i+8) := by
    rw [pow_add,show (2:ℝ)^8 = 256 by norm_num]
    exact mul_le_mul_of_nonneg_right (height_power i 3) (by norm_num)
  have h₅ : (s:ℝ) * (R' * t^8) * inflate t h * (i^3*256) ≤ R * 2^t := by
    calc
      _ ≤ (2:ℝ)^(i+2) * (R*2^(1+(t-i)/64) * 2^(8*digits t)) *
          2^(4*digits t*(group t-h)) * 2^(3*digits i+8) := by
        exact mul_le_mul (mul_le_mul (mul_le_mul v.size
          (mul_le_mul hg (height_power t 8) (by positivity) (by positivity))
          (by positivity) (by positivity)) (inflate_le h₁ h)
          h₃ (by positivity)) h₄ (by positivity) (by positivity)
      _ ≤ R * 2^t := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) h₂) h₀.le)
        simp only [pow_add]
        exact le_of_eq (by ring)
  unfold density finalRate
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  simpa only [mul_assoc] using h₅

theorem late_total (T : Finset ℕ) (A : ℕ → ℝ) (level : ℕ → ℕ)
    (ht : ∀ t ∈ T, i+live i < t) (hu : ∀ t ∈ T, t ≤ i^2)
    (hh : ∀ t ∈ T, group i ≤ level t) (hr : ∀ t ∈ T, 0 ≤ A t)
    (hg : ∀ t ∈ T, A t ≤ R*2^(1+(t-i)/64)) :
    (s:ℝ) * (∑ t ∈ T, density (A t) t (level t)) ≤ R/(256*i) := by
  have hi : 0 < (i:ℝ) := by exact_mod_cast v.large.1
  have h₀ : T ⊆ Icc 1 (i^2) := fun t h => mem_Icc.mpr ⟨by have := ht t h; omega,hu t h⟩
  have h₁ : (T.card:ℝ) ≤ (i:ℝ)^2 := by
    exact_mod_cast (show T.card ≤ i^2 by simpa using card_le_card h₀)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (i:ℝ)^3*256)
  rw [mul_sum,sum_mul]
  refine (sum_le_sum (s := T) fun t h =>
    v.late_price (ht t h) (hu t h) (hh t h) (hr t h) (hg t h)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h₁ v.pos.le).trans_eq ?_
  field_simp

end Scale
end
end Erdos1183.Near.Schedule
