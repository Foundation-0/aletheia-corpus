import Conjectures.Asides.Xkcd2529Branches

/-! # The discarded small thresholds cost at most half the error allowance -/

namespace MarbleWalk.Approx.Parameters

variable {N k m : ℕ} {z : ℝ} (p : Parameters N k m z)
include p

theorem m_le_power : (m:ℝ) ≤ z^8 := by
  have e : m ≤ N*m := Nat.le_mul_of_pos_left _ p.Npos
  exact (show (m:ℝ) ≤ N*(m:ℝ) by exact_mod_cast e).trans p.m_le

theorem group_count :
    (↑(N*k:ℕ):ℝ) ≤ 5*z^8*((groups k (m-1):ℝ)+4) := by
  have hp := p.m_two
  have hg : k ≤ 5*(m-1)*(groups k (m-1)+4) := by
    have h₁ := Nat.mod_lt k (show 0 < 5*(m-1) by omega)
    have h₂ := Nat.mod_add_div k (5*(m-1))
    have h₃ : k/(5*(m-1))+1 ≤ groups k (m-1)+4 := by unfold groups;omega
    apply le_trans _ (Nat.mul_le_mul_left (5*(m-1)) h₃)
    rw [Nat.mul_add,mul_one]
    omega
  have h : N*k ≤ 5*(N*m)*(groups k (m-1)+4) := by
    apply (Nat.mul_le_mul_left N hg).trans
    rw [← mul_assoc,← mul_assoc,mul_comm N 5,mul_assoc 5 N]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  exact (show (↑(N*k:ℕ):ℝ) ≤ 5*(N*(m:ℝ))*((groups k (m-1):ℝ)+4) by
    exact_mod_cast h).trans (by gcongr; exact p.m_le)

private theorem plenty :
    5*z^8 * (24*((space (2*(N*m+2))).card:ℝ)) ≤ groups k (m-1) := by
  have hp := p.z_pos
  have he := p.room
  have hs := Real.sqrt_nonneg (↑(N*k:ℕ):ℝ)
  have h₁ := mul_le_mul_of_nonneg_right he hs
  rw [Real.mul_self_sqrt (by positivity)] at h₁
  have h₂ : z^8 ≤ (z^8)^2 * Real.sqrt (N*k:ℕ) := by
    have e := one_le_pow₀ p.z_one (n := 8)
    exact (le_self_pow₀ e (by decide : 2 ≠ 0)).trans
      (le_mul_of_one_le_right (sq_nonneg _) (e.trans p.root_le))
  apply le_of_mul_le_mul_left _ (pow_pos hp 8)
  have h₃ := mul_le_mul_of_nonneg_left (detour_price p) (sq_nonneg (z^8))
  linarith [p.group_count,pow_pos hp 8]

theorem early_le : early N k m ≤ Real.exp (-z) / 2 := by
  have hp := p.z_pos
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by have := p.m_two;omega)
  have ht := count_pos (2*(N*m+2))
  rw [early,le_div_iff₀ (by norm_num : (0:ℝ)<2),← Real.log_le_log_iff (by positivity)
    (Real.exp_pos _),Real.log_exp,← mul_assoc,
    mul_right_comm,mul_assoc (m:ℝ),Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
    neg_div,← sub_eq_add_neg]
  have h : Real.log ((m:ℝ)*(2*2)) ≤ 4*z^8 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < (m:ℝ)*(2*2) by positivity),p.m_le_power]
  have hc := (le_div_iff₀ (show 0 < 24*((space (2*(N*m+2))).card:ℝ) by positivity)).mpr p.plenty
  have hz : z ≤ z^8 := le_self_pow₀ p.z_one (by decide)
  exact sub_le_iff_le_add.mpr (h.trans (by linarith only [hc,hz]))

end MarbleWalk.Approx.Parameters
