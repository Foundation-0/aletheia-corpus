import Conjectures.KoiranRealTau.Signs

/-!
# Assembling the roots
-/

namespace KoiranRealTau

open Real Finset Filter Topology

noncomputable section

lemma ratio_eventually (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, 1 ≤ M ∧ 2 ≤ M ∧ ((M : ℝ) + 1) ^ n ≤ (1 + ε / 2) * (M : ℝ) ^ n := by
  have h1 : Tendsto (fun M : ℕ => (1 + 1 / (M : ℝ)) ^ n) atTop (𝓝 ((1 + 0) ^ n)) :=
    (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).pow n
  have h2 := h1.eventually (gt_mem_nhds (show (1 + 0 : ℝ) ^ n < 1 + ε / 2 by simp; linarith))
  filter_upwards [h2, eventually_ge_atTop 2] with M hM hM2
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  refine ⟨by omega, hM2, ?_⟩
  have : ((M : ℝ) + 1) ^ n = (1 + 1 / (M : ℝ)) ^ n * (M : ℝ) ^ n := by
    rw [← mul_pow]; congr 1; field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right hM.le (by positivity)

/-- The reflection `x ↦ 1 / x` of a root of `Ff`. -/
lemma Ff_inv {n M L : ℕ} (hn : 1 ≤ n) (hL : 2 ^ (n + 1) < L) (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x)
    (h : Ff n M L x = 0) : Ff n M L (1 / x) = 0 := by
  have hs := sum_aE_eq hn hL hM
  have key : ∀ e : ℕ → ℕ, ∏ i ∈ range (n + 1), (1 + (1 / x) ^ e i) =
      (∏ i ∈ range (n + 1), (1 + x ^ e i)) / x ^ (∑ i ∈ range (n + 1), e i) := by
    intro e
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : x ^ e i ≠ 0 := (pow_pos hx _).ne'
    rw [one_div, inv_pow]
    field_simp
    ring
  unfold Ff Pf Qf at *
  rw [key (aE n M L), key (bE n M L), hs, ← sub_div, h, zero_div]

end

end KoiranRealTau
