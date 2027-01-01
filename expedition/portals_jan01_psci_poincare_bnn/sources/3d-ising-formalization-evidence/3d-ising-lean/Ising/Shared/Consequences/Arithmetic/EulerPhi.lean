import Ising.Shared.Theta.Products.EulerPhiBounds

/-!
# The Euler-function asymptotic: statement C50 of `Challenge_full.lean`
-/

open Filter Topology

namespace Ising3D

/-- `(1 - (e^{-s})^j) / s → j` as `s → 0⁺` (the derivative of `s ↦ 1 - e^{-js}` at `0`). -/
theorem one_sub_exp_neg_pow_div_tendsto (j : ℕ) :
    Tendsto (fun s : ℝ ↦ (1 - Real.exp (-s) ^ j) / s) (𝓝[>] 0) (𝓝 (j : ℝ)) := by
  have h : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s) ^ j) (j : ℝ) 0 := by
    have := (((Real.hasDerivAt_exp (-(0 : ℝ))).comp 0 (hasDerivAt_neg 0)).fun_pow j).const_sub 1
    simpa using this
  simpa [div_eq_inv_mul] using h.tendsto_slope_zero_right

/-- `oddEvenHead (e^{-s}) M → ∏_{m<M} (2m+2)/(2m+1)` as `s → 0⁺`. -/
theorem oddEvenHead_exp_neg_tendsto (M : ℕ) :
    Tendsto (fun s : ℝ ↦ oddEvenHead (Real.exp (-s)) M) (𝓝[>] 0)
      (𝓝 (∏ m ∈ Finset.range M, ((2 * m + 2 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) := by
  have h : Tendsto (fun s : ℝ ↦ ∏ m ∈ Finset.range M,
      (1 - Real.exp (-s) ^ (2 * m + 2)) / s / ((1 - Real.exp (-s) ^ (2 * m + 1)) / s))
      (𝓝[>] 0) (𝓝 (∏ m ∈ Finset.range M, ((2 * m + 2 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ))) :=
    tendsto_finsetProd _ fun m _ ↦ (one_sub_exp_neg_pow_div_tendsto _).div
      (one_sub_exp_neg_pow_div_tendsto _) (by positivity)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact Finset.prod_congr rfl fun m _ ↦ div_div_div_cancel_right₀ (ne_of_gt hs) _ _

/-- The squared head `(∏_{m<M} (2m+2)/(2m+1))² / (2M+1)` is Mathlib's Wallis product `W M`. -/
theorem wallis_head_sq_div (M : ℕ) :
    (∏ m ∈ Finset.range M, ((2 * m + 2 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ^ 2 /
        ((2 * M + 1 : ℕ) : ℝ) = Real.Wallis.W M := by
  induction M with
  | zero => simp [Real.Wallis.W]
  | succ M ih =>
    rw [Real.Wallis.W_succ, ← ih, Finset.prod_range_succ]
    push_cast
    field_simp
    ring

/-- **C50** (PI-5 correction): with `t = e^{-s}`, `φ(t²)²/φ(t) ~ √(π/(2s))` as `s → 0⁺`. -/
theorem eulerPhi_ratio_asymptotic :
    Tendsto (fun s : ℝ ↦
        eulerPhi (Real.exp (-2 * s)) ^ 2 / eulerPhi (Real.exp (-s)) /
          Real.sqrt (Real.pi / (2 * s)))
      (𝓝[>] 0) (𝓝 1) := by
  have hlow : ∀ M : ℕ, Tendsto (fun s : ℝ ↦ oddEvenHead (Real.exp (-s)) M ^ 2 /
      ((1 - Real.exp (-s) ^ (2 * M + 1)) / s) * (2 / Real.pi))
      (𝓝[>] 0) (𝓝 (Real.Wallis.W M * (2 / Real.pi))) := by
    intro M
    rw [← wallis_head_sq_div]
    exact (((oddEvenHead_exp_neg_tendsto M).pow 2).div (one_sub_exp_neg_pow_div_tendsto _)
      (by positivity)).mul_const _
  have hupp : ∀ M : ℕ, Tendsto (fun s : ℝ ↦ oddEvenHead (Real.exp (-s)) M ^ 2 /
      ((1 - Real.exp (-s) ^ (2 * M + 1)) / s) * (2 / Real.pi) *
        ((1 - Real.exp (-s) ^ (2 * M + 2)) / s / ((1 - Real.exp (-s) ^ (2 * M + 1)) / s)))
      (𝓝[>] 0) (𝓝 (Real.Wallis.W M * (2 / Real.pi) *
        (((2 * M + 2 : ℕ) : ℝ) / ((2 * M + 1 : ℕ) : ℝ)))) := fun M ↦
    (hlow M).mul ((one_sub_exp_neg_pow_div_tendsto _).div (one_sub_exp_neg_pow_div_tendsto _)
      (by positivity))
  have hbound : ∀ M : ℕ, ∀ s : ℝ, 0 < s →
      oddEvenHead (Real.exp (-s)) M ^ 2 / ((1 - Real.exp (-s) ^ (2 * M + 1)) / s) *
          (2 / Real.pi) ≤
        (eulerPhi (Real.exp (-2 * s)) ^ 2 / eulerPhi (Real.exp (-s))) ^ 2 *
          (2 * s / Real.pi) ∧
      (eulerPhi (Real.exp (-2 * s)) ^ 2 / eulerPhi (Real.exp (-s))) ^ 2 *
          (2 * s / Real.pi) ≤
        oddEvenHead (Real.exp (-s)) M ^ 2 / ((1 - Real.exp (-s) ^ (2 * M + 1)) / s) *
          (2 / Real.pi) *
          ((1 - Real.exp (-s) ^ (2 * M + 2)) / s / ((1 - Real.exp (-s) ^ (2 * M + 1)) / s)) := by
    intro M s hs
    have hq0 : 0 < Real.exp (-s) := Real.exp_pos _
    have hq1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hq2 : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by
      rw [sq, ← Real.exp_add]
      ring_nf
    have hc : 0 ≤ 2 * s / Real.pi := by positivity
    rw [hq2]
    refine ⟨?_, ?_⟩
    · calc _ = oddEvenHead (Real.exp (-s)) M ^ 2 / (1 - Real.exp (-s) ^ (2 * M + 1)) *
              (2 * s / Real.pi) := by
            rw [div_div_eq_mul_div]
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (eulerPhi_ratio_sq_ge hq0 hq1 M) hc
    · calc _ ≤ oddEvenHead (Real.exp (-s)) M ^ 2 * (1 - Real.exp (-s) ^ (2 * M + 2)) /
              (1 - Real.exp (-s) ^ (2 * M + 1)) ^ 2 * (2 * s / Real.pi) :=
            mul_le_mul_of_nonneg_right (eulerPhi_ratio_sq_le hq0 hq1 M) hc
        _ = _ := by
            rw [div_div_div_cancel_right₀ hs.ne', div_div_eq_mul_div]
            generalize 1 - Real.exp (-s) ^ (2 * M + 1) = A
            ring
  have hF : Tendsto (fun s : ℝ ↦
      (eulerPhi (Real.exp (-2 * s)) ^ 2 / eulerPhi (Real.exp (-s))) ^ 2 * (2 * s / Real.pi))
      (𝓝[>] 0) (𝓝 1) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hW : Tendsto (fun M : ℕ ↦ Real.Wallis.W M * (2 / Real.pi)) atTop (𝓝 1) := by
        have h := Real.Wallis.tendsto_W_nhds_pi_div_two.mul_const (2 / Real.pi)
        have h1 : Real.pi / 2 * (2 / Real.pi) = 1 := by
          field_simp
        rwa [h1] at h
      obtain ⟨M, hM⟩ := (hW.eventually (lt_mem_nhds ha)).exists
      filter_upwards [(hlow M).eventually (lt_mem_nhds hM), self_mem_nhdsWithin] with s hs hs0
      exact hs.trans_le (hbound M s hs0).1
    · obtain ⟨M, hM⟩ := exists_nat_gt (1 / (b - 1))
      have hb1 : 0 < b - 1 := by linarith
      have hMb : 1 < (M : ℝ) * (b - 1) := (div_lt_iff₀ hb1).1 hM
      have hWle : Real.Wallis.W M * (2 / Real.pi) ≤ 1 := by
        have h := Real.Wallis.W_le M
        rw [mul_div_assoc', div_le_one Real.pi_pos]
        linarith
      have hr : ((2 * M + 2 : ℕ) : ℝ) / ((2 * M + 1 : ℕ) : ℝ) < b := by
        push_cast
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      have hlt : Real.Wallis.W M * (2 / Real.pi) *
          (((2 * M + 2 : ℕ) : ℝ) / ((2 * M + 1 : ℕ) : ℝ)) < b := by
        calc _ ≤ 1 * (((2 * M + 2 : ℕ) : ℝ) / ((2 * M + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hWle (by positivity)
          _ < b := by rwa [one_mul]
      filter_upwards [(hupp M).eventually (gt_mem_nhds hlt), self_mem_nhdsWithin] with s hs hs0
      exact (hbound M s hs0).2.trans_lt hs
  have hsqrt := hF.sqrt
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : 0 < s := hs
  have hR : 0 < eulerPhi (Real.exp (-2 * s)) ^ 2 / eulerPhi (Real.exp (-s)) :=
    div_pos (pow_pos (eulerPhi_pos (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))) 2)
      (eulerPhi_pos (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)))
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR.le, div_eq_mul_inv _ (Real.sqrt _),
    ← Real.sqrt_inv, inv_div]

end Ising3D
