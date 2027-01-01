import Ising.Shared.Foundations.Prelude

/-!
# The low-temperature discriminator, finite Euler side: statement C47 of `Challenge_full.lean`
-/

open Filter Topology

namespace Ising3D

/-- Second-order Taylor bound: `1 - exp (-y) = y - y² / 2 + O(y³)` for `0 ≤ y ≤ 1`. -/
lemma abs_one_sub_exp_neg_sub_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |1 - Real.exp (-y) - (y - y ^ 2 / 2)| ≤ y ^ 3 / 4 := by
  have h := Real.exp_bound (x := -y) (by rw [abs_neg, abs_of_nonneg hy0]; exact hy1)
    (n := 3) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg hy0] at h
  rw [← abs_neg]
  calc |-(1 - Real.exp (-y) - (y - y ^ 2 / 2))|
      = |Real.exp (-y) - (1 + -y + y ^ 2 / 2)| := by ring_nf
    _ ≤ y ^ 3 * (4 / 18) := by convert h using 2; norm_num
    _ ≤ y ^ 3 / 4 := by nlinarith [pow_nonneg hy0 3]

/-- For `0 < y ≤ 1/2`, `log (1 - exp (-y)) - log y = -y / 2 + O(y²)`. -/
lemma abs_log_one_sub_exp_neg_sub_log_le {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1 / 2) :
    |Real.log (1 - Real.exp (-y)) - Real.log y + y / 2| ≤ 3 * y ^ 2 := by
  set r := 1 - Real.exp (-y) - (y - y ^ 2 / 2) with hr
  have hrb : |r| ≤ y ^ 3 / 4 := abs_one_sub_exp_neg_sub_le hy0.le (by linarith)
  set u := -y / 2 + r / y with hu
  have hφ : (1 - Real.exp (-y)) / y = 1 + u := by
    rw [hu, hr]
    field_simp
    ring
  have hrdiv : |r / y| ≤ y ^ 2 / 4 := by
    rw [abs_div, abs_of_pos hy0, div_le_iff₀ hy0]
    nlinarith
  have hub : |u| ≤ y := by
    calc |u| ≤ |-y / 2| + |r / y| := abs_add_le _ _
      _ ≤ y / 2 + y ^ 2 / 4 := by
          rw [neg_div, abs_neg, abs_of_pos (by linarith)]
          linarith
      _ ≤ y := by nlinarith
  have hlog := Real.abs_log_sub_add_sum_range_le (x := -u)
    (by rw [abs_neg]; linarith) 1
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero,
    div_one, sub_neg_eq_add, abs_neg, Nat.reduceAdd, sq_abs] at hlog
  have hlog' : |Real.log (1 + u) - u| ≤ 2 * y ^ 2 := by
    have h1 : u ^ 2 / (1 - |u|) ≤ 2 * y ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : u ^ 2 ≤ y ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hub 2
      nlinarith
    calc |Real.log (1 + u) - u| = |-u + Real.log (1 + u)| := by ring_nf
      _ ≤ 2 * y ^ 2 := hlog.trans h1
  have hne : 1 - Real.exp (-y) ≠ 0 := by
    have : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  rw [← Real.log_div hne hy0.ne', hφ]
  calc |Real.log (1 + u) + y / 2| = |(Real.log (1 + u) - u) + r / y| := by
        rw [hu]
        ring_nf
    _ ≤ |Real.log (1 + u) - u| + |r / y| := abs_add_le _ _
    _ ≤ 3 * y ^ 2 := by nlinarith [sq_nonneg y]

/-- `(log (1 - exp (-y)) - log y) / y → -1/2` as `y → 0⁺`. -/
lemma tendsto_log_one_sub_exp_neg_sub_log_div :
    Tendsto (fun y : ℝ ↦ (Real.log (1 - Real.exp (-y)) - Real.log y) / y) (𝓝[>] 0)
      (𝓝 (-1 / 2)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (a := fun y : ℝ ↦ 3 * y) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
    have hb := abs_log_one_sub_exp_neg_sub_log_le hy.1 hy.2.le
    rw [Real.norm_eq_abs]
    have hy0 : y ≠ 0 := hy.1.ne'
    have : (Real.log (1 - Real.exp (-y)) - Real.log y) / y - -1 / 2 =
        (Real.log (1 - Real.exp (-y)) - Real.log y + y / 2) / y := by
      field_simp
      ring
    rw [this, abs_div, abs_of_pos hy.1, div_le_iff₀ hy.1]
    nlinarith
  · have : Tendsto (fun y : ℝ ↦ 3 * y) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const.mul continuous_id).tendsto (0 : ℝ)
        (f := fun y : ℝ ↦ 3 * y)
    exact tendsto_nhdsWithin_of_tendsto_nhds this

/-- For `n ≥ 1`, `(log (1 - exp (-n z)) - log n - log z) / z → -n / 2` as `z → 0⁺`. -/
lemma tendsto_log_one_sub_exp_neg_nat_mul {n : ℕ} (hn : 0 < n) :
    Tendsto (fun z : ℝ ↦
        (Real.log (1 - Real.exp (-(n : ℝ) * z)) - Real.log n - Real.log z) / z)
      (𝓝[>] 0) (𝓝 (-(n : ℝ) / 2)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmul : Tendsto (fun z : ℝ ↦ (n : ℝ) * z) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have : Tendsto (fun z : ℝ ↦ (n : ℝ) * z) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_const.mul continuous_id).tendsto (0 : ℝ)
          (f := fun z : ℝ ↦ (n : ℝ) * z)
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_pos hn' hz
  have h := (tendsto_log_one_sub_exp_neg_sub_log_div.comp hmul).const_mul (n : ℝ)
  rw [show (n : ℝ) * (-1 / 2) = -(n : ℝ) / 2 by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz : (0 : ℝ) < z := hz
  simp only [Function.comp_apply]
  rw [Real.log_mul hn'.ne' hz.ne', neg_mul]
  field_simp
  ring

/-- **C47** (low-T discriminator, finite Euler side): with `z = -log t`, a finite Euler-log
diagonal `g(t) = -Σ_{n ≤ N₀} e_n log(1 - tⁿ)` with `Σ e_n = 0` has `z`-coefficient
`½ Σ n e_n ∈ ½ℤ`: `g(e^{-z}) = -Σ e_n log n + (½ Σ n e_n) z + o(z)`. -/
theorem finiteEulerLog_lowT_coefficient (N₀ : ℕ) (e : ℕ → ℤ)
    (hsum : ∑ n ∈ Finset.Icc 1 N₀, e n = 0) :
    Tendsto (fun z : ℝ ↦
        ((-∑ n ∈ Finset.Icc 1 N₀, (e n : ℝ) * Real.log (1 - Real.exp (-(n : ℝ) * z))) +
          ∑ n ∈ Finset.Icc 1 N₀, (e n : ℝ) * Real.log n) / z)
      (𝓝[>] 0) (𝓝 (1 / 2 * ∑ n ∈ Finset.Icc 1 N₀, (n : ℝ) * e n)) := by
  have hsumR : ∑ n ∈ Finset.Icc 1 N₀, (e n : ℝ) = 0 := by exact_mod_cast hsum
  have hlim : Tendsto (fun z : ℝ ↦ -∑ n ∈ Finset.Icc 1 N₀, (e n : ℝ) *
      ((Real.log (1 - Real.exp (-(n : ℝ) * z)) - Real.log n - Real.log z) / z)) (𝓝[>] 0)
      (𝓝 (-∑ n ∈ Finset.Icc 1 N₀, (e n : ℝ) * (-(n : ℝ) / 2))) := by
    refine (tendsto_finsetSum _ fun n hn ↦ ?_).neg
    have hn0 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
    exact (tendsto_log_one_sub_exp_neg_nat_mul hn0).const_mul _
  have hval : -∑ n ∈ Finset.Icc 1 N₀, (e n : ℝ) * (-(n : ℝ) / 2) =
      1 / 2 * ∑ n ∈ Finset.Icc 1 N₀, (n : ℝ) * e n := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hval] at hlim
  refine hlim.congr fun z ↦ ?_
  simp only [mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hsumR, zero_mul, sub_zero]
  ring

end Ising3D
