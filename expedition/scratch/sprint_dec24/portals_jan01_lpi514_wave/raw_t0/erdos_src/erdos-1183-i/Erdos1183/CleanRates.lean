import Erdos1183.CleanAllowance

/-!
Independent positive-level thinnings. The last two groups use a
fourth-root denominator. Older prefixes use the fourth power itself.
The arithmetic is entirely discrete, including the live trigger.
-/
namespace Erdos1183.Near.Schedule
open Finset
open scoped Classical
noncomputable section

variable {i t a h d D m : ℕ} {R : ℝ}

def root4 (i : ℕ) : ℕ := max 2 (Nat.sqrt (Nat.sqrt i))

def divisor (t a h : ℕ) : ℕ := if a ≤ h+1 then root4 t else t^4

def rate (t a h : ℕ) : ℝ := 1 / (divisor t a h)

def trigger (R : ℝ) (i : ℕ) : ℕ := ⌈R / root4 i⌉₊

theorem root4_two (i : ℕ) : 2 ≤ root4 i := le_max_left _ _

theorem root4_pos (i : ℕ) : 0 < (root4 i:ℝ) :=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (root4_two i))

theorem root4_mono (hi : i ≤ t) : root4 i ≤ root4 t :=
  max_le_max le_rfl (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hi))

theorem root4_upper (hi : 16 ≤ i) : root4 i ^ 4 ≤ i := by
  have h : 2 ≤ Nat.sqrt (Nat.sqrt i) := Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr hi)
  unfold root4
  rw [max_eq_right h,show (4:ℕ) = 2*2 by decide,pow_mul]
  exact (Nat.pow_le_pow_left (Nat.sqrt_le' _) 2).trans (Nat.sqrt_le' _)

theorem root4_lower (h : m^4 ≤ i) : m ≤ root4 i := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul] at h
  exact le_trans (Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr h)) (le_max_right _ _)

theorem root4_sq (hi : 16 ≤ i) : root4 i ^ 2 ≤ i := by
  refine le_trans ?_ (root4_upper hi)
  exact Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) (root4_two i)) (by decide)

theorem divisor_ge (ht : 16 ≤ t) (a h : ℕ) : 2 ≤ divisor t a h := by
  unfold divisor
  split
  · exact root4_two t
  · exact le_trans (by decide : 2 ≤ 16^4) (Nat.pow_le_pow_left ht 4)

theorem divisor_le (ht : 16 ≤ t) (a h : ℕ) : divisor t a h ≤ t^4 := by
  unfold divisor
  split
  · refine le_trans ?_ ((root4_upper ht).trans (Nat.le_self_pow (by decide) _))
    exact Nat.le_self_pow (by decide) _
  · exact le_rfl

theorem rate_bounds (ht : 16 ≤ t) (a h : ℕ) : 0 < rate t a h ∧ rate t a h ≤ 1/2 := by
  have hd : (2:ℝ) ≤ divisor t a h := by exact_mod_cast divisor_ge ht a h
  have hp : 0 < (divisor t a h:ℝ) := by linarith only [hd]
  exact ⟨by unfold rate; positivity,one_div_le_one_div_of_le (by norm_num) hd⟩

theorem rate_valid (ht : 16 ≤ t) (a h : ℕ) : rate t a h ∈ Set.Icc (0:ℝ) 1 := by
  have he := rate_bounds ht a h
  exact ⟨he.1.le,he.2.trans (by norm_num)⟩

theorem late_rate (hi : 16 ≤ i) (ht : i < t) (hD : 256*(D+1)^2 ≤ root4 i)
    (he : a ≤ h+1 → t-i ≤ D) :
    rate t a h ≤ 1 / (256*((((t-i:ℕ):ℝ)+1)^2)) := by
  have hh : 256*(t-i+1)^2 ≤ divisor t a h := by
    unfold divisor
    split
    · rename_i hx
      exact (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (Nat.add_le_add_right
        (he hx) 1) 2)).trans (hD.trans (root4_mono ht.le))
    · have h₀ : 256 ≤ t^2 := Nat.pow_le_pow_left (hi.trans ht.le) 2
      have h₁ : t-i+1 ≤ t := by omega
      exact (Nat.mul_le_mul h₀ (Nat.pow_le_pow_left h₁ 2)).trans_eq (by ring)
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast hh

theorem rate_gap (hi : 16 ≤ i) (hm : 1 ≤ m) (hD : 256*(D+1)^2 ≤ root4 i)
    (he : a ≤ h+1 → d+1 ≤ D) :
    16 * ((allowance m d:ℝ)+1) * rate (i+(d+1)) a h ≤ gap m d := by
  apply gap_ok hm (rate_bounds (by omega) _ _).1.le
  simpa only [Nat.add_sub_cancel_left] using
    late_rate (t := i+(d+1)) (a := a) (h := h) hi (by omega) hD
      (fun hx => by rw [Nat.add_sub_cancel_left]; exact he hx)

end
end Erdos1183.Near.Schedule
