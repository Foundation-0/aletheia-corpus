import Ising.Shared.HighField.Virial.Definitions

/-!
# The scalar block equation: the algebraic branches `D_K`, `A_K`, `g_K` (stage K6, Claim 1)

For `K ≥ 0` and `|ρ| < R_K = a²/32` the radicand `u = 1 + 4(β - 1)ρ(1 - ρ)` satisfies
`|u - 1| < (33/256) β a² ≤ 33/256 < 1/4`, so the principal square root `D_K = u^{1/2}` is
holomorphic with positive real part, `A_K = (1 - 2ρ + D_K)/2` has positive real part (hence is
holomorphic and nonvanishing, with a holomorphic principal logarithm), and `1 - ρ` has positive
real part.  Consequently `g_K = 6 log A_K - 5 log(1 - ρ)` is holomorphic on the disc,
`exp g_K = A_K⁶ (1 - ρ)⁻⁵`, and `A_K` solves `A² - (1 - 2ρ) A - β ρ (1 - ρ) = 0`.
-/

open Filter Topology Metric

namespace Ising3D

noncomputable section

/-- On the disc `|ρ| < R_K` the radicand of `D_K` stays within `1/4` of `1`. -/
theorem blockEq_radicand_bound {K : ℝ} (hK : 0 ≤ K) {ρ : ℂ} (hρ : ‖ρ‖ < blockRed_radius K) :
    ‖4 * ((blockRed_beta K : ℂ) - 1) * ρ * (1 - ρ)‖ < 1 / 4 := by
  have hβ := blockEq_one_le_beta hK
  have ha := blockEq_act_pos K
  have hβa := blockEq_beta_mul_act_sq_le_one hK
  have hb0 : 0 ≤ blockRed_beta K - 1 := by linarith
  have hr : ‖ρ‖ ≤ blockRed_act K ^ 2 / 32 := hρ.le
  have hr' : ‖ρ‖ ≤ 1 / 32 := hρ.le.trans (blockEq_radius_le hK)
  have ha2 : 0 < blockRed_act K ^ 2 := by positivity
  have h1 : ‖(1 : ℂ) - ρ‖ ≤ 1 + ‖ρ‖ := by
    calc ‖(1 : ℂ) - ρ‖ ≤ ‖(1 : ℂ)‖ + ‖ρ‖ := norm_sub_le _ _
      _ = 1 + ‖ρ‖ := by rw [norm_one]
  have h2 : ‖(blockRed_beta K : ℂ) - 1‖ = blockRed_beta K - 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg hb0]
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [norm_mul, norm_mul, norm_mul, h2, h4]
  calc 4 * (blockRed_beta K - 1) * ‖ρ‖ * ‖(1 : ℂ) - ρ‖
      ≤ 4 * (blockRed_beta K - 1) * ‖ρ‖ * (1 + ‖ρ‖) := by gcongr
    _ ≤ 4 * (blockRed_beta K - 1) * (blockRed_act K ^ 2 / 32) * (33 / 32) := by
        gcongr
        linarith
    _ = 33 / 256 * (blockRed_beta K * blockRed_act K ^ 2 - blockRed_act K ^ 2) := by ring
    _ < 1 / 4 := by linarith

/-- `D_K² = 1 + 4(β - 1)ρ(1 - ρ)` (any `ρ`: the principal square root squares back). -/
theorem blockEq_D_sq (K : ℝ) (ρ : ℂ) :
    blockRed_D K ρ ^ 2 = 1 + 4 * ((blockRed_beta K : ℂ) - 1) * ρ * (1 - ρ) := by
  unfold blockRed_D
  rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
  exact Complex.cpow_nat_inv_pow _ two_ne_zero

/-- `A_K` solves the quadratic `A² - (1 - 2ρ) A - β ρ (1 - ρ) = 0` (any `ρ`). -/
theorem blockEq_A_quadratic (K : ℝ) (ρ : ℂ) :
    blockRed_A K ρ ^ 2 - (1 - 2 * ρ) * blockRed_A K ρ - (blockRed_beta K : ℂ) * ρ * (1 - ρ) =
      0 := by
  unfold blockRed_A
  linear_combination (1 / 4 : ℂ) * blockEq_D_sq K ρ

/-- The principal square root of `1 + v` with `|v| < 1` has positive real part: writing
`1 + v = r e^{iθ}` with `|θ| < π/2`, the root is `√r e^{iθ/2}` and `cos(θ/2) > 0`. -/
theorem blockEq_branch_sqrt_re_pos {v : ℂ} (hv : ‖v‖ < 1) :
    0 < ((1 + v) ^ (1 / 2 : ℂ)).re := by
  have hre : 0 < (1 + v).re := by
    have h := abs_le.1 (Complex.abs_re_le_norm v)
    simp only [Complex.add_re, Complex.one_re]
    linarith [h.1]
  have hne : (1 + v) ≠ 0 := fun h ↦ by
    rw [h] at hre
    simp at hre
  rw [Complex.cpow_def_of_ne_zero hne, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have harg : |Complex.arg (1 + v)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have him : (Complex.log (1 + v) * (1 / 2 : ℂ)).im = Complex.arg (1 + v) / 2 := by
    rw [← Complex.log_im]
    simp
    ring
  rw [him]
  have h := abs_lt.1 harg
  constructor <;> linarith [Real.pi_pos]

/-- On the disc `|ρ| < R_K` the radicand `1 + 4(β - 1)ρ(1 - ρ)` lies in the slit plane. -/
theorem blockEq_branch_radicand_mem_slitPlane {K : ℝ} (hK : 0 ≤ K) {ρ : ℂ}
    (hρ : ‖ρ‖ < blockRed_radius K) :
    1 + 4 * ((blockRed_beta K : ℂ) - 1) * ρ * (1 - ρ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_of_norm_lt_one (by linarith [blockEq_radicand_bound hK hρ])

/-- On the disc `|ρ| < R_K` the square root `D_K` has positive real part. -/
theorem blockEq_D_re_pos {K : ℝ} (hK : 0 ≤ K) {ρ : ℂ} (hρ : ‖ρ‖ < blockRed_radius K) :
    0 < (blockRed_D K ρ).re :=
  blockEq_branch_sqrt_re_pos (by linarith [blockEq_radicand_bound hK hρ])

/-- On the disc `|ρ| < R_K` the function `A_K` has positive real part. -/
theorem blockEq_A_re_pos {K : ℝ} (hK : 0 ≤ K) {ρ : ℂ} (hρ : ‖ρ‖ < blockRed_radius K) :
    0 < (blockRed_A K ρ).re := by
  have hD := blockEq_D_re_pos hK hρ
  have hR := blockEq_radius_le hK
  have h := abs_le.1 (Complex.abs_re_le_norm ρ)
  have hA : (blockRed_A K ρ).re = (1 - 2 * ρ.re + (blockRed_D K ρ).re) / 2 := by
    unfold blockRed_A
    simp
  rw [hA]
  linarith [h.2]

/-- On the disc `|ρ| < R_K`, `1 - ρ ≠ 0`. -/
theorem blockEq_one_sub_ne_zero {K : ℝ} (hK : 0 ≤ K) {ρ : ℂ} (hρ : ‖ρ‖ < blockRed_radius K) :
    (1 : ℂ) - ρ ≠ 0 := by
  intro h
  have h1 : ρ = 1 := (sub_eq_zero.1 h).symm
  rw [h1, norm_one] at hρ
  linarith [blockEq_radius_le hK]

/-- On the disc `|ρ| < R_K`, `1 - ρ` has positive real part, hence lies in the slit plane. -/
theorem blockEq_branch_one_sub_mem_slitPlane {K : ℝ} (hK : 0 ≤ K) {ρ : ℂ}
    (hρ : ‖ρ‖ < blockRed_radius K) : (1 : ℂ) - ρ ∈ Complex.slitPlane := by
  have hR := blockEq_radius_le hK
  have h := abs_le.1 (Complex.abs_re_le_norm ρ)
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  simp only [Complex.sub_re, Complex.one_re]
  linarith [h.2]

/-- On the disc `|ρ| < R_K`, `A_K(ρ)` lies in the slit plane (positive real part). -/
theorem blockEq_branch_A_mem_slitPlane {K : ℝ} (hK : 0 ≤ K) {ρ : ℂ}
    (hρ : ‖ρ‖ < blockRed_radius K) : blockRed_A K ρ ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inl (blockEq_A_re_pos hK hρ))

/-- `A_K(0) = 1`. -/
theorem blockEq_A_zero (K : ℝ) : blockRed_A K 0 = 1 := by
  unfold blockRed_A blockRed_D
  simp

/-- `g_K(0) = 0`. -/
theorem blockEq_g_zero (K : ℝ) : blockRed_g K 0 = 0 := by
  unfold blockRed_g
  rw [blockEq_A_zero]
  simp

/-- **Claim 1 (branches).** `A_K` is holomorphic and nonvanishing, and `g_K` is holomorphic, on
`|ρ| < a²/32`. -/
theorem blockRed_branches {K : ℝ} (hK : 0 ≤ K) :
    DifferentiableOn ℂ (blockRed_A K) (ball 0 (blockRed_radius K)) ∧
      (∀ ρ ∈ ball (0 : ℂ) (blockRed_radius K), blockRed_A K ρ ≠ 0) ∧
      DifferentiableOn ℂ (blockRed_g K) (ball 0 (blockRed_radius K)) := by
  have hu : DifferentiableOn ℂ
      (fun ρ : ℂ ↦ 1 + 4 * ((blockRed_beta K : ℂ) - 1) * ρ * (1 - ρ))
      (ball 0 (blockRed_radius K)) := by fun_prop
  have hD : DifferentiableOn ℂ (blockRed_D K) (ball 0 (blockRed_radius K)) :=
    hu.cpow_const fun ρ hρ ↦ blockEq_branch_radicand_mem_slitPlane hK (mem_ball_zero_iff.1 hρ)
  have hA : DifferentiableOn ℂ (blockRed_A K) (ball 0 (blockRed_radius K)) :=
    (((differentiableOn_const 1).sub (differentiableOn_id.const_mul 2)).add hD).div_const 2
  have hAs : ∀ ρ ∈ ball (0 : ℂ) (blockRed_radius K), blockRed_A K ρ ∈ Complex.slitPlane :=
    fun ρ hρ ↦ blockEq_branch_A_mem_slitPlane hK (mem_ball_zero_iff.1 hρ)
  have h1s : ∀ ρ ∈ ball (0 : ℂ) (blockRed_radius K), (1 : ℂ) - ρ ∈ Complex.slitPlane :=
    fun ρ hρ ↦ blockEq_branch_one_sub_mem_slitPlane hK (mem_ball_zero_iff.1 hρ)
  refine ⟨hA, fun ρ hρ ↦ Complex.slitPlane_ne_zero (hAs ρ hρ), ?_⟩
  exact ((hA.clog hAs).const_mul 6).sub
    ((((differentiableOn_const 1).sub differentiableOn_id).clog h1s).const_mul 5)

/-- On the disc `|ρ| < R_K`, `exp g_K = A_K⁶ / (1 - ρ)⁵`. -/
theorem blockEq_exp_g {K : ℝ} (hK : 0 ≤ K) {ρ : ℂ} (hρ : ‖ρ‖ < blockRed_radius K) :
    Complex.exp (blockRed_g K ρ) = blockRed_A K ρ ^ 6 / (1 - ρ) ^ 5 := by
  have hA : blockRed_A K ρ ≠ 0 :=
    Complex.slitPlane_ne_zero (blockEq_branch_A_mem_slitPlane hK hρ)
  have h1 := blockEq_one_sub_ne_zero hK hρ
  unfold blockRed_g
  rw [Complex.exp_sub, Complex.exp_ofNat_mul, Complex.exp_ofNat_mul, Complex.exp_log hA,
    Complex.exp_log h1]

end

end Ising3D
