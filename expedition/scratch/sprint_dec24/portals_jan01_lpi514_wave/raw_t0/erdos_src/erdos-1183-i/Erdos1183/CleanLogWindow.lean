import Erdos1183.CleanGroups

/-!
An explicit large-height regime. The fourth root dominates the square
of the early window, giving all rate-versus-gap and cumulative future
estimates with deterministic constants.
-/
namespace Erdos1183.Near.Schedule
open Finset
noncomputable section

variable {i t d h n : ℕ}

def Large (i : ℕ) : Prop := 0 < i ∧ 256 ≤ Nat.log 2 i

private theorem log_power (hn : 256 ≤ n) :
    (256 * (8192*(n+1)+1)^2)^4 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h₀ : 16 * (8192*(n+1+1)+1) ≤ 17 * (8192*(n+1)+1) := by omega
    have h₁ := Nat.pow_le_pow_left h₀ 8
    rw [mul_pow,mul_pow] at h₁
    have h₂ : (8192*(n+1+1)+1)^8 ≤ 2 * (8192*(n+1)+1)^8 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 16^8 by decide)
      refine h₁.trans ?_
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)
    rw [pow_succ' 2 n]
    refine le_trans ?_ (Nat.mul_le_mul_left 2 ih)
    have hpow (x : ℕ) : (256*x^2)^4 = 256^4*x^8 := by rw [mul_pow,← pow_mul]
    rw [hpow,hpow,mul_left_comm 2]
    exact Nat.mul_le_mul_left _ h₂

theorem Large.sixteen (hi : Large i) : 16 ≤ i :=
  le_trans (by decide : 16 ≤ 2^4)
    ((Nat.pow_le_pow_right (by decide) (show 4 ≤ Nat.log 2 i by have := hi.2; omega)).trans (Nat.pow_log_le_self 2 hi.1.ne'))

theorem Large.window (hi : Large i) : 256*(early i+1)^2 ≤ root4 i :=
  root4_lower ((log_power hi.2).trans (Nat.pow_log_le_self 2 hi.1.ne'))

theorem Large.early_le (hi : Large i) : early i ≤ i := by
  have h₀ : early i ≤ 256*(early i+1)^2 := by
    have h₁ := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (early i+1)
    omega
  exact h₀.trans (hi.window.trans
    ((Nat.le_self_pow (by decide) _).trans (root4_upper hi.sixteen)))

theorem Large.live_le (hi : Large i) : i + live i ≤ 2*i := by
  have hh := hi.early_le
  unfold live early at *
  omega

theorem Large.later_gap (hi : Large i) (hh : h ≤ group i + 1) {m : ℕ} (hm : 1 ≤ m) :
    16 * ((allowance m d:ℝ)+1) * rate (i+(d+1)) (group (i+(d+1))) h ≤ gap m d := by
  apply rate_gap hi.sixteen hm hi.window
  intro he
  simpa only [Nat.add_sub_cancel_left] using early_width hi.1 hi.early_le hh he

theorem Large.total_hits (hi : Large i) (hh : h ≤ group i + 1) (n : ℕ) :
    ∑ j ∈ range n, rate (i+(j+1)) (group (i+(j+1))) h ≤ (1:ℝ)/256 := by
  apply later_rates hi.sixteen hi.window
  intro j _ he
  simpa only [Nat.add_sub_cancel_left] using early_width hi.1 hi.early_le hh he

end
end Erdos1183.Near.Schedule
