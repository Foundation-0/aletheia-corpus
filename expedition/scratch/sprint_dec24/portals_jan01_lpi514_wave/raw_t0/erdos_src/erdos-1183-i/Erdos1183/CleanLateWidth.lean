import Erdos1183.CleanDensity

/-!
Relative exponent estimate for late admission. A growth envelope
of one extra bit and one bit per 64 heights suffices up to i squared.
The first additional group is charged at its full width.
-/
namespace Erdos1183.Near.Schedule
noncomputable section

variable {i t h : ℕ}

theorem digits_square (hi : 0 < i) (ht : t ≤ i^2) : digits t ≤ 2*digits i := by
  refine (digits_mono ht).trans ?_
  apply Nat.log_lt_of_lt_pow (by positivity : i^2 ≠ 0)
  rw [mul_comm,pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) i) (by decide)

theorem Large.late_digits (hi : Large i) (ht : t ≤ i^2) :
    1024*(12*digits t) ≤ 1024*(12*digits i + 12) + (t-i) := by
  by_cases he : t ≤ 2*i
  · have := next_digits hi.1 he
    omega
  have := digits_square hi.1 ht
  have := hi.bits_small
  omega

theorem Large.late_width (hi : Large i) (ht : i ≤ t) (hu : t ≤ i^2)
    (hh : group i ≤ h) :
    128*(4*digits t*(group t-h)) ≤ 128*(4*digits t)+(t-i) := by
  let k := group t - group i - 1
  have he : group t - h ≤ 1+k := by unfold k; omega
  have hw : 128*(4*digits t*k) ≤ t-i := by
    calc
      _ ≤ 128*(4*(2*digits i)*k) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (digits_square hi.1 hu)))
      _ = k*(1024*digits i) := by ring
      _ ≤ t-i := growth_bound hi.1 ht
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)).trans ?_
  rw [mul_add,mul_one,mul_add]
  omega

theorem Large.late_bits (hi : Large i) (ht : i+live i < t) (hu : t ≤ i^2)
    (hh : group i ≤ h) :
    (i+2) + (1+(t-i)/64) + 8*digits t + 4*digits t*(group t-h) +
      3*digits i + 8 ≤ t := by
  have hw := hi.late_width (by omega : i ≤ t) hu hh
  have hd := hi.late_digits hu
  have hb : 257 ≤ digits i := Nat.succ_le_succ hi.2
  unfold live at ht
  omega

end
end Erdos1183.Near.Schedule
