import AbcConjecture.NumberFields.RootDiscriminantBound.Degree

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem planeLoss_le (d : ℕ) (hd : 2 ≤ d) :
    36 * (((d + d : ℕ) : ℝ) ^ (Nat.clog 2 (d + d) + 1) * Real.exp (Real.log (d + d : ℕ) * (1 + Real.log (d + d : ℕ) / 2))) *
      ((d + d : ℕ) : ℝ) ^ (Nat.clog 2 (d + d) + 2) ≤ Real.exp (8 * (1 + Real.log d) ^ 2) := by
  set c := Nat.clog 2 (d + d)
  set L := Real.log ((d + d : ℕ) : ℝ)
  set l := Real.log (d : ℝ)
  set t := Real.log 2
  have hN : (0 : ℝ) < ((d + d : ℕ) : ℝ) := by positivity
  have hdR : (0 : ℝ) < d := by positivity
  have hL : L = t + l := by
    simp only [L, t, l]
    rw [← Real.log_mul (by norm_num) hdR.ne']
    congr 1
    push_cast
    ring
  have ht1 := Real.log_two_gt_d9
  have ht2 := Real.log_two_lt_d9
  have hl : t ≤ l := Real.log_le_log (by norm_num) (by exact_mod_cast hd)
  have hc : (c : ℝ) * t ≤ t + L := by
    have h1 : 1 < d + d := by omega
    have h : ((2 : ℝ) ^ c.pred) < ((d + d : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pred_clog_lt_self (by norm_num) h1
    have h' := Real.log_lt_log (by positivity) h
    rw [Real.log_pow] at h'
    have h3 : (c : ℝ) ≤ (c.pred : ℝ) + 1 := by
      exact_mod_cast (by rw [Nat.pred_eq_sub_one]; omega : c ≤ c.pred + 1)
    nlinarith
  have h36 : Real.log 36 ≤ 6 * t := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hpow : ∀ k : ℕ, ((d + d : ℕ) : ℝ) ^ k = Real.exp (k * L) := fun k => by
    rw [Real.exp_nat_mul, Real.exp_log hN]
  rw [hpow, hpow, ← Real.exp_log (by norm_num : (0 : ℝ) < 36), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  push_cast
  have hL0 : 0 ≤ L := by rw [hL]; linarith
  have key : t * (2 * c * L) ≤ 2 * L * (t + L) := by nlinarith [mul_le_mul_of_nonneg_right hc hL0]
  rw [hL] at key ⊢
  nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ t), sq_nonneg (l - t), mul_pos (by linarith : (0 : ℝ) < t) (by linarith : (0 : ℝ) < l)]

end AbcNumberFields.DegreeFree
