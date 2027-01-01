import Ising.Shared.HighField.Operator.Curves

/-!
# AOO construction, stage S5: the fixed point and its holomorphy

For `w ∈ [0, 1]`, `|z| ≤ 1/32` the iterates `R^n(0)` stay in the closed ball of radius `1/4`,
consecutive iterates differ by at most `2^{-n} / 4`, and they converge to `aooUStar w z`, which
lies in the closed ball of radius `1/4` and is a fixed point of `R` (`aooUStar_mem`,
`aooUStar_fixed`, and their versions on the closed disc). The iterates are holomorphic curves
in `z` (`aooR_iterate_differentiableOn`, from `AooCurves.lean`), and the scalar `z ↦ c(u_*(z))`
is holomorphic on the open disc `|z| < 1/32` as the uniform limit of the holomorphic functions
`z ↦ c(R_z^n(0))` (`aooScalar_differentiableOn`).
-/

open Filter Topology Metric

namespace Ising3D

section FixedPoint

variable {w : ℝ} {z : ℂ}

/-- The iterates `R^n(0)` stay in the closed ball of radius `1/4`. -/
theorem norm_aooR_iterate_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) (n : ℕ) :
    ‖(aooR w z)^[n] 0‖ ≤ 1 / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact aooR_maps_ball hw0 hw1 hz ih

/-- Consecutive iterates of `R` from `0` differ by at most `2^{-n} / 4`. -/
theorem norm_aooR_iterate_succ_sub_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (n : ℕ) : ‖(aooR w z)^[n + 1] 0 - (aooR w z)^[n] 0‖ ≤ 1 / 4 * (1 / 2) ^ n := by
  induction n with
  | zero =>
    rw [zero_add, Function.iterate_zero_apply, sub_zero, pow_zero, mul_one]
    exact norm_aooR_iterate_le hw0 hw1 hz 1
  | succ n ih =>
    have e1 : (aooR w z)^[n + 1 + 1] 0 = aooR w z ((aooR w z)^[n + 1] 0) :=
      Function.iterate_succ_apply' _ _ _
    have e2 : (aooR w z)^[n + 1] 0 = aooR w z ((aooR w z)^[n] 0) :=
      Function.iterate_succ_apply' _ _ _
    have h := aooR_lipschitz hw0 hw1 hz (norm_aooR_iterate_le hw0 hw1 hz (n + 1))
      (norm_aooR_iterate_le hw0 hw1 hz n)
    rw [← e1, ← e2] at h
    rw [pow_succ]
    linarith

/-- The iterates `R^n(0)` converge to `aooUStar`. -/
theorem tendsto_aooR_iterate (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) :
    Tendsto (fun n : ℕ ↦ (aooR w z)^[n] 0) atTop (𝓝 (aooUStar w z)) := by
  have hc : CauchySeq fun n : ℕ ↦ (aooR w z)^[n] 0 := by
    refine cauchySeq_of_le_geometric (1 / 2) (1 / 4) (by norm_num) fun n ↦ ?_
    rw [dist_comm, dist_eq_norm]
    exact norm_aooR_iterate_succ_sub_le hw0 hw1 hz n
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

/-- **Iteration error of the fixed point**: `‖R^n(0) - u_*‖ ≤ 2^{-(n+1)}`. -/
theorem norm_aooR_iterate_sub_aooUStar_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (n : ℕ) : ‖(aooR w z)^[n] 0 - aooUStar w z‖ ≤ 1 / 2 * (1 / 2) ^ n := by
  have h := dist_le_of_le_geometric_of_tendsto (1 / 2) (1 / 4) (by norm_num)
    (f := fun n : ℕ ↦ (aooR w z)^[n] 0) (fun n ↦ by
      rw [dist_comm, dist_eq_norm]
      exact norm_aooR_iterate_succ_sub_le hw0 hw1 hz n)
    (tendsto_aooR_iterate hw0 hw1 hz) n
  rw [dist_eq_norm] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- The fixed point lies in the closed ball of radius `1/4`, for `|z| ≤ 1/32`. -/
theorem aooUStar_mem_closed (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) :
    ‖aooUStar w z‖ ≤ 1 / 4 :=
  le_of_tendsto' (tendsto_aooR_iterate hw0 hw1 hz).norm (norm_aooR_iterate_le hw0 hw1 hz)

/-- `u_*` is a fixed point of `R`, for `|z| ≤ 1/32`. -/
theorem aooUStar_fixed_closed (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) :
    aooUStar w z = aooR w z (aooUStar w z) := by
  have h1 : Tendsto (fun n : ℕ ↦ (aooR w z)^[n + 1] 0) atTop (𝓝 (aooUStar w z)) :=
    (tendsto_aooR_iterate hw0 hw1 hz).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ ↦ (aooR w z)^[n + 1] 0) atTop
      (𝓝 (aooR w z (aooUStar w z))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 : Tendsto (fun n : ℕ ↦ 1 / 2 * ‖(aooR w z)^[n] 0 - aooUStar w z‖) atTop (𝓝 0) := by
      have h4 := (tendsto_iff_norm_sub_tendsto_zero.1
        (tendsto_aooR_iterate hw0 hw1 hz)).const_mul (1 / 2 : ℝ)
      simpa using h4
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h3
    rw [Function.iterate_succ_apply']
    exact aooR_lipschitz hw0 hw1 hz (norm_aooR_iterate_le hw0 hw1 hz n)
      (aooUStar_mem_closed hw0 hw1 hz)
  exact tendsto_nhds_unique h1 h2

end FixedPoint

/-- **[S5]** The fixed point lies in the closed ball of radius `1/4`. -/
theorem aooUStar_mem {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    ‖aooUStar w z‖ ≤ 1 / 4 := aooUStar_mem_closed hw0 hw1 hz.le

/-- **[S5]** `u_*` is a fixed point of `R`. -/
theorem aooUStar_fixed {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    aooUStar w z = aooR w z (aooUStar w z) := aooUStar_fixed_closed hw0 hw1 hz.le

/-- The iterates `z ↦ R_z^n(0)` are holomorphic curves on the open disc `|z| < 1/32`. -/
theorem aooR_iterate_differentiableOn {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ) :
    DifferentiableOn ℂ (fun z ↦ (aooR w z)^[n] 0) (ball 0 (1 / 32)) := by
  have hzU : ∀ z ∈ ball (0 : ℂ) (1 / 32), ‖z‖ ≤ 1 / 32 := fun z hz ↦
    (mem_ball_zero_iff.1 hz).le
  induction n with
  | zero => exact differentiableOn_const 0
  | succ n ih =>
    have h := aooR_differentiableOn isOpen_ball hw0 hw1 hzU ih
      (fun z hz ↦ norm_aooR_iterate_le hw0 hw1 (hzU z hz) n)
    exact h.congr fun z _ ↦ Function.iterate_succ_apply' _ _ _

/-- **[S5] Holomorphy of the scalar**: `z ↦ c(u_*(z))` is holomorphic on `|z| < 1/32` (the
uniform limit of the holomorphic functions `z ↦ c(R_z^n(0))`). -/
theorem aooScalar_differentiableOn {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    DifferentiableOn ℂ (fun z ↦ aooC w z (aooUStar w z)) (ball 0 (1 / 32)) := by
  have hzU : ∀ z ∈ ball (0 : ℂ) (1 / 32), ‖z‖ ≤ 1 / 32 := fun z hz ↦
    (mem_ball_zero_iff.1 hz).le
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := atTop)
    (F := fun (n : ℕ) z ↦ aooC w z ((aooR w z)^[n] 0)) ?_
    (Eventually.of_forall fun n ↦ aooC_differentiableOn isOpen_ball hw0 hw1 hzU
      (aooR_iterate_differentiableOn hw0 hw1 n)
      (fun z hz ↦ norm_aooR_iterate_le hw0 hw1 (hzU z hz) n)) isOpen_ball
  refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2) ^ n) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (1 / 2 : ℝ)
    simpa using h
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ?_ hn
  exact (aooC_lipschitz hw0 hw1 (hzU z hz) (norm_aooR_iterate_le hw0 hw1 (hzU z hz) n)
    (aooUStar_mem_closed hw0 hw1 (hzU z hz))).trans
    (norm_aooR_iterate_sub_aooUStar_le hw0 hw1 (hzU z hz) n)

end Ising3D
