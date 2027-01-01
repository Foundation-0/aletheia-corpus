import Erdos1183.CleanNominal

/-!
A single credit for the repeated original cases, with explicit
finite constants. All four possible stale sites have already been
deducted. The current-copy lower tails require no old-hit information.
-/
namespace Erdos1183.Near.Schedule
noncomputable section

def originCredit (R : ℝ) (i : ℕ) := R*i^2/4

namespace Scale
variable {J i s c j : ℕ} {R : ℝ} (v : Scale J i s R)

include v

theorem high : (64:ℝ) ≤ i := by
  have h₁ := v.large.bits_small
  have h₂ := digits_pos i
  exact_mod_cast (show 64 ≤ i by omega)

theorem mean_power (j : ℕ) : 1000000*(R*i^4) ≤ mean J i s R j := by
  have h₁ : (2000000:ℝ) ≤ (i:ℝ)^4 :=
    (by norm_num : (2000000:ℝ) ≤ 64^4).trans (pow_le_pow_left₀ (by norm_num) v.high _)
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ R*i^4 by have := v.pos; positivity)
  linarith only [h₂,v.mean_lower j]

theorem paid_power (hj : j ≤ group i) :
    4*(R*i^4) ≤ beta i j * mean J i s R (j+1) := by
  have h₁ := beta_large v.large.1 (hj.trans (group_le v.large.1))
  have h₂ : 0 ≤ mean J i s R (j+1) := le_trans (by positivity) (v.mean_large _)
  have h₃ : 0 ≤ R*i^4 := by have := v.pos; positivity
  linarith only [mul_le_mul_of_nonneg_right h₁ h₂,v.mean_power (j+1),h₃]

theorem short_risk (hj : j ≤ group i) :
    Real.exp (-(slope i)^2 * (beta i j * mean J i s R (j+1))/8) ≤
      Real.exp (-R*i^2/32) := by
  rw [Real.exp_le_exp]
  have hi : 0 < (i:ℝ) := by exact_mod_cast v.large.1
  have he := mul_le_mul_of_nonneg_left (v.paid_power hj) (sq_nonneg (slope i))
  have hh : (slope i)^2 * (4 * (R*i^4)) = R*i^2/4 := by
    unfold slope
    field_simp
  linarith only [he,hh]

theorem area : 4096 ≤ R*i^2 := by
  have h₀ := le_mul_of_one_le_right v.pos.le (one_le_pow₀ v.one (n := 2))
  linarith only [h₀,v.mass,v.one]

theorem error_credit : (quotaErrors R i:ℝ) ≤ originCredit R i / 2 := by
  have hi : 0 < (i:ℝ) := by exact_mod_cast v.large.1
  have h₁ : R / (1024*i) ≤ R/1024 :=
    div_le_div_of_nonneg_left v.pos.le (by norm_num)
      (by linarith only [v.one])
  have h₂ := le_mul_of_one_le_right v.pos.le (one_le_pow₀ v.one (n := 2))
  unfold originCredit
  linarith only [h₁,h₂,v.error_max,v.pos]

theorem excess_credit :
    originCredit R i ≤ ((excess R i + 1 - 4:ℕ):ℝ) * (1/2) := by
  have h₀ : R*i^2 ≤ (excess R i:ℝ) := Nat.le_ceil _
  have h₁ : (excess R i:ℝ) ≤ ((excess R i + 1 - 4:ℕ):ℝ) + 3 := by
    exact_mod_cast (show excess R i ≤ excess R i + 1 - 4 + 3 by omega)
  unfold originCredit
  linarith only [v.area,h₀,h₁]

theorem support_area (hc : quota J i s R (group i) ≤ c) :
    4*(R*i^2) ≤ c * gate J i R (group i) := by
  have ht := v.quota_rate le_rfl hc
  have hp := v.paid_power le_rfl
  have hx : (i:ℝ)^2 ≤ (i:ℝ)^4 := pow_le_pow_right₀ v.one (by decide)
  linarith only [ht,hp,mul_le_mul_of_nonneg_left hx v.pos.le]

theorem support_credit (hc : quota J i s R (group i) ≤ c) :
    originCredit R i ≤ ((c-4:ℕ):ℝ) * (gate J i R (group i)/2) := by
  have h₀ : (c:ℝ) ≤ ((c-4:ℕ):ℝ) + 4 := by exact_mod_cast (show c ≤ c-4+4 by omega)
  have hp := v.gate_valid (group i)
  unfold originCredit
  linarith only [v.area,v.support_area hc,hp.2,mul_le_mul_of_nonneg_right h₀ hp.1]

end Scale
end
end Erdos1183.Near.Schedule
