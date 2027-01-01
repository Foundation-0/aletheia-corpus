import Erdos1183.CleanReplay
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp

/-!
Discrete allowance schedule. The telescoping rational profile avoids
an infinite series. Its real decrement is bounded by the gap between
the earlier required integer count and the later failure threshold.
-/
namespace Erdos1183.Near.Schedule
open Finset
open scoped Classical
noncomputable section

variable {i t d m a h : ℕ} {p R : ℝ}

def quotaErrors (R : ℝ) (i : ℕ) := ⌊R / (1024*i)⌋₊

def reserve (m d : ℕ) : ℝ := m * (7/8 + 1/(8*((d:ℝ)+1)))

def allowance (m d : ℕ) := ⌊reserve m d⌋₊

theorem reserve_nonneg (m d : ℕ) : 0 ≤ reserve m d := by unfold reserve; positivity

theorem reserve_upper (m d : ℕ) : reserve m d ≤ m := by
  have he : 1/(8*((d:ℝ)+1)) ≤ 1/8 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) d])
  unfold reserve
  calc
    _ ≤ m * (7/8 + 1/8 : ℝ) := mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity)
    _ = _ := by ring

@[simp] theorem allowance_zero (m : ℕ) : allowance m 0 = m := by
  have he : reserve m 0 = (m:ℝ) := by simp only [reserve,Nat.cast_zero]; ring
  rw [allowance,he,Nat.floor_natCast]

theorem allowance_upper (m d : ℕ) : allowance m d ≤ m :=
  Nat.floor_le_of_le (reserve_upper m d)

theorem allowance_lower (hm : 3 ≤ m) (d : ℕ) : (m:ℝ)/2 < allowance m d := by
  have h₀ : (3:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ := Nat.lt_floor_add_one (reserve m d)
  unfold allowance
  have h₂ : (7:ℝ)/8 * m ≤ reserve m d := by
    rw [reserve,mul_add,mul_comm ((7:ℝ)/8)]
    exact le_add_of_nonneg_right (by positivity)
  linarith only [h₀,h₁,h₂]

def drop (m d : ℕ) : ℝ := (m:ℝ) / (8 * ((d:ℝ)+1)^2)

def gap (m d : ℕ) : ℝ := (allowance m d:ℝ) + 1 - allowance m (d+1)

theorem drop_le (m d : ℕ) : drop m (d+1) ≤ gap m d := by
  have h₁ : reserve m d < (allowance m d:ℝ) + 1 := Nat.lt_floor_add_one _
  have h₂ : (allowance m (d+1):ℝ) ≤ reserve m (d+1) := Nat.floor_le (reserve_nonneg _ _)
  refine le_trans ?_ (sub_le_sub h₁.le h₂)
  unfold drop reserve
  rw [Nat.cast_add,Nat.cast_one]
  field_simp
  nlinarith only [Nat.cast_nonneg (α := ℝ) m]

theorem gap_ok (hm : 1 ≤ m) (hp : 0 ≤ p)
    (hr : p ≤ 1 / (256 * (((d+1:ℕ):ℝ)+1)^2)) :
    16 * ((allowance m d:ℝ)+1)*p ≤ gap m d := by
  have he : (allowance m d:ℝ)+1 ≤ 2*m := by
    have h₀ : (1:ℝ) ≤ m := by exact_mod_cast hm
    have h₁ : (allowance m d:ℝ) ≤ m := Nat.cast_le.mpr (allowance_upper m d)
    linarith only [h₀,h₁]
  refine le_trans ?_ (drop_le m d)
  calc
    _ ≤ 16*(2*m)*(1/(256 * (((d+1:ℕ):ℝ)+1)^2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hr hp (by positivity)
    _ = drop m (d+1) := by unfold drop; field_simp; ring

theorem drop_risk (m d : ℕ) :
    Real.exp (-(gap m d)/8) ≤ Real.exp (-(m:ℝ)/(64 * (((d+1:ℕ):ℝ)+1)^2)) := by
  rw [Real.exp_le_exp]
  refine le_trans (div_le_div_of_nonneg_right (neg_le_neg (drop_le m d))
    (by norm_num : (0:ℝ) ≤ 8)) ?_
  unfold drop
  exact le_of_eq (by field_simp; ring)

end
end Erdos1183.Near.Schedule
