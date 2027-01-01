import Erdos1183.GrowthBasics

/-! Exact integer interpolation between successive powers of two
over a grid with d equal subdivisions. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}


def meter (d x : ℕ) := 2^(x/d) * (d+x%d)

theorem meter_size (hd : 0 < d) (x : ℕ) :
    2^(x/d)*d ≤ meter d x ∧ meter d x < 2^(x/d+1)*d := by
  rw [meter,pow_succ,mul_assoc]
  exact ⟨Nat.mul_le_mul_left _ (by omega),Nat.mul_lt_mul_of_pos_left
    (by have := Nat.mod_lt x hd; omega) (by positivity)⟩

theorem div_parts (d x : ℕ) : x%d + d*(x/d) = x := Nat.mod_add_div _ _

theorem meter_mono (hd : 0 < d) : Monotone (meter d) := by
  intro x y h
  rcases (show x/d ≤ y/d from Nat.div_le_div_right h).eq_or_lt with he|he
  · have hh := div_parts d x
    rw [he] at hh
    rw [meter,meter,he]
    exact Nat.mul_le_mul_left _ (by have := div_parts d y; omega)
  exact (meter_size hd x).2.le.trans
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he)).trans (meter_size hd y).1)

theorem meter_gain (hd : 0 < d) (h : x ≤ y) (he : y ≤ x+d) :
    meter d y * d ≤ meter d x * (d+2*(y-x)) := by
  have hh := div_parts d x
  have ht := div_parts d y
  have hu : y/d ≤ x/d+1 := (Nat.div_le_div_right he).trans (le_of_eq (Nat.add_div_right x hd))
  have hv : x/d ≤ y/d := Nat.div_le_div_right h
  have hl : x+(y-x) = y := Nat.add_sub_of_le h
  unfold meter
  rcases hu.eq_or_lt with hq|hq
  · rw [hq,mul_add,mul_one] at ht
    rw [hq,pow_succ,mul_assoc,mul_assoc,mul_assoc]
    apply Nat.mul_le_mul_left
    rw [← mul_assoc 2]
    have hv' := Nat.mod_lt x hd
    have h1 : 2*(d+y%d) ≤ d+x%d+2*(y-x) := by omega
    refine (Nat.mul_le_mul_right _ h1).trans ?_
    rw [add_mul,mul_add (d+x%d),mul_comm (2*(y-x))]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  · have hq : y/d = x/d := by omega
    rw [hq] at ht
    rw [hq,mul_assoc,mul_assoc]
    apply Nat.mul_le_mul_left
    have h1 : d+y%d ≤ d+x%d+2*(y-x) := by omega
    refine (Nat.mul_le_mul_right _ h1).trans ?_
    rw [add_mul,mul_add (d+x%d)]
    rw [mul_comm (2*(y-x))]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

end
end Erdos1183.Growth
