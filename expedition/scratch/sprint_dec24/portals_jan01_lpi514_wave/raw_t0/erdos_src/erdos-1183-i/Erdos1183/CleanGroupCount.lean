import Erdos1183.CleanLogWindow

/-! A uniform bit cost for every product of the faster gates. -/
namespace Erdos1183.Near.Schedule
noncomputable section

variable {i : ℕ}

theorem digits_sqrt (hi : 0 < i) :
    digits i ≤ 2 * digits (Nat.sqrt i) := by
  have h₁ : i < (Nat.sqrt i + 1)^2 := by
    rw [pow_two]
    exact Nat.sqrt_lt.mp (Nat.lt_succ_self _)
  have h₂ : Nat.sqrt i + 1 ≤ 2^(digits (Nat.sqrt i)) :=
    Nat.lt_pow_succ_log_self (by decide) _
  apply Nat.log_lt_of_lt_pow hi.ne'
  rw [mul_comm, pow_mul]
  exact h₁.trans_le (Nat.pow_le_pow_left h₂ 2)

theorem Large.sqrt_bound (hi : Large i) :
    32768 * digits i ≤ Nat.sqrt i := by
  have h₀ := digits_pos i
  have h₁ := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (early i+1)
  have h₂ := hi.window
  have hs : 2 ≤ Nat.sqrt i := Nat.le_sqrt'.mpr ((by decide : 2^2 ≤ 16).trans hi.sixteen)
  have hm : root4 i ≤ Nat.sqrt i := max_le hs (Nat.sqrt_le_self _)
  unfold early at *
  omega

theorem Large.bits_small (hi : Large i) : 32768 * digits i ≤ i :=
  hi.sqrt_bound.trans (Nat.sqrt_le_self _)

theorem Large.group_count (hi : Large i) : 4096 * group i * digits i ≤ 9*i := by
  let m := Nat.sqrt i
  have hm : 0 < m := by
    have h₀ := hi.sqrt_bound
    have hh := digits_pos i
    unfold m
    omega
  have hu : 4096*(group m + 1)*digits i ≤ i := by
    have h₀ : 8192*digits i ≤ m := by have := hi.sqrt_bound; unfold m; omega
    calc
      _ ≤ 4096*(2*m)*digits i := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by have := group_le hm; omega))
      _ = m * (8192*digits i) := by ring
      _ ≤ m * m := Nat.mul_le_mul_left _ h₀
      _ ≤ i := by rw [← pow_two]; exact Nat.sqrt_le' _
  let k := group i - group m - 1
  have hv : 4096*k*digits i ≤ 8*i := by
    calc
      _ ≤ 4096*k*(2 * digits m) := Nat.mul_le_mul_left _ (digits_sqrt hi.1)
      _ = 8 * (k*(1024*digits m)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((growth_bound hm (Nat.sqrt_le_self _)).trans
        (Nat.sub_le _ _))
  have hh : group i ≤ k + (group m+1) := by unfold k; omega
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4096 hh)).trans ?_
  rw [mul_add,add_mul]
  omega

theorem Large.width_cost (hi : Large i) :
    100 * (i/4096 + 8*digits i + 4 * digits i * group i) ≤ i := by
  have h := hi.group_count
  have hh := hi.bits_small
  rw [mul_assoc] at h
  rw [show 4*digits i*group i = 4*(group i*digits i) by ring]
  omega

end
end Erdos1183.Near.Schedule
