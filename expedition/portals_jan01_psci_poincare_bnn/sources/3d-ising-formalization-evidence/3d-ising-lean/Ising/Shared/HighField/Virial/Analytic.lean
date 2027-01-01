import Ising.Shared.HighField.Virial.Coefficients
import Ising.Shared.HighField.Virial.Branch

/-!
# The scalar block equation: the conditional analytic part (stage K6, part 2)

Claims 1–3 of `block_statement.md`, proved from three explicit HYPOTHESES:

* `BlockEqMayerHyp K` (Stage 2, the Mayer bridge `n! b_n = aⁿ c_n`),
* `BlockEqTreeIdHyp K` (Stage 3, the formal block-tree identity `ρ = λ exp(B'(ρ))` on `ℤ³`),
* `BlockEqTreeSumHyp K` (Stage 4, the tree evaluation `Σ_m S_{m+1,T₆} ρ^m/m! = g_K(ρ)` on the
  disc `|ρ| < R_K`).

With `W(s) = F_K'(ζ(s))/a` (`blockEq_an_W`) and `B_K' = log W` on the disc
(`blockEq_an_bder_hasSum`):

* `blockEq_an_summable`: `B_K'`, `B_K` and `I_K` converge on `|ρ| < R_K` (Claim 1);
* `blockEq_an_bder_eq_g_add_kernel`: `B_K' = g_K + I_K` (Claim 1);
* `blockEq_an_densityEq_iff`: for `|r| < R_K` the scalar equation at `(z, r)` reads
  `r = a z W(r)`;
* `blockEq_an_density_physical`: `ρ(z) = z F_K'(z)` solves the scalar equation for `|z| < a/64`
  (Claim 2, existence);
* `blockEq_an_density_unique`: two germs continuous at `0`, vanishing at `0` and solving the
  scalar equation near `0` coincide near `0` (Claim 2, uniqueness; a direct contraction
  argument, no implicit function theorem);
* `blockEq_an_legendre`: `F_K = ρ + B_K(ρ) - ρ B_K'(ρ)` for `|z| < a/64` (Claim 2);
* `blockEq_an_global_selection`: Claim 3.

Only `BlockEqMayerHyp` and `BlockEqTreeIdHyp` are needed for the statements that do not involve
the kernel `I_K` (convergence of `B_K'` and `B_K`, the Legendre form).
-/

open Filter Topology Metric
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-- Hypothesis of Stage 2 (the Mayer bridge): `n! b_n(K) = aⁿ c_{n,ℤ³}` for every `n ≥ 1`. -/
def BlockEqMayerHyp (K : ℝ) : Prop :=
  ∀ m : ℕ, ((m + 1).factorial : ℝ) * mayerCoeff (m + 1) K =
    blockRed_act K ^ (m + 1) * blockRed_connSum blockRed_cubicGraph 0 (blockRed_beta K) m

/-- Hypothesis of Stage 3 (the formal block-tree identity on `ℤ³`): `ρ = λ exp(B'(ρ))`. -/
def BlockEqTreeIdHyp (K : ℝ) : Prop :=
  blockRed_rhoSer blockRed_cubicGraph 0 (blockRed_beta K) =
    PowerSeries.X * (PowerSeries.exp ℝ).subst
      ((blockRed_bderSer blockRed_cubicGraph 0 (blockRed_beta K)).subst
        (blockRed_rhoSer blockRed_cubicGraph 0 (blockRed_beta K)))

/-- Hypothesis of Stage 4 (the tree evaluation): on `|ρ| < R_K` the `T₆` block series sums to
`g_K`. -/
def BlockEqTreeSumHyp (K : ℝ) : Prop :=
  ∀ ρ : ℂ, ‖ρ‖ < blockRed_radius K →
    HasSum (fun m : ℕ ↦ ((blockRed_ST K m / m.factorial : ℝ) : ℂ) * ρ ^ m) (blockRed_g K ρ)

/-! ### Claim 1: convergence and `B_K' = g_K + I_K` -/

/-- `B_K' = log W` on the disc `|s| < R_K`. -/
theorem blockEq_an_bder_eq {K : ℝ} (hK : 0 ≤ K) (h2 : BlockEqMayerHyp K)
    (h3 : BlockEqTreeIdHyp K) {s : ℂ} (hs : ‖s‖ < blockRed_radius K) :
    blockRed_bder K s = Complex.log (blockEq_an_W K s) :=
  (blockEq_an_bder_hasSum hK h2 h3 hs).tsum_eq

/-- `S_{m+2}/(m+1)! = (S_{m+2}/(m+2)!) (m+2)`: the coefficients of `B_K'` are those of the
termwise derivative of `B_K`. -/
theorem blockEq_an_bderCoeff_succ (K : ℝ) (m : ℕ) :
    blockRed_bderCoeff K (m + 1) =
      blockRed_SZ K (m + 1) / (m + 2).factorial * ((m : ℝ) + 2) := by
  unfold blockRed_bderCoeff
  have h1 : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((m + 2).factorial : ℝ) = ((m : ℝ) + 2) * (m + 1).factorial := by
    rw [show m + 2 = (m + 1) + 1 from rfl, Nat.factorial_succ]
    push_cast
    ring
  rw [h2]
  have h3 : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- The series defining `B_K` converges on the disc `|s| < R_K`. -/
theorem blockEq_an_summable_bfun {K : ℝ} (hK : 0 ≤ K) (h2 : BlockEqMayerHyp K)
    (h3 : BlockEqTreeIdHyp K) {s : ℂ} (hs : ‖s‖ < blockRed_radius K) :
    Summable fun m : ℕ ↦
      ((blockRed_SZ K (m + 1) / (m + 2).factorial : ℝ) : ℂ) * s ^ (m + 2) := by
  have hs1 : ‖s‖ ≤ 1 := by linarith [blockEq_radius_le hK]
  have hsum := (summable_nat_add_iff 1).2 (blockEq_an_bder_hasSum hK h2 h3 hs).summable.norm
  refine Summable.of_norm_bounded hsum fun m ↦ ?_
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have e : ((blockRed_SZ K (m + 1) / (m + 2).factorial : ℝ) : ℂ) * s ^ (m + 2) =
      (blockRed_bderCoeff K (m + 1) : ℂ) * s ^ (m + 1) * (s / ((m : ℂ) + 2)) := by
    rw [blockEq_an_bderCoeff_succ]
    have : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp
    ring
  rw [e, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  have e2 : ‖(m : ℂ) + 2‖ = (m : ℝ) + 2 := by
    have : ((m : ℂ) + 2) = (((m : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg hm.le]
  rw [norm_div, e2, div_le_one hm]
  linarith

/-- Under the tree evaluation, the kernel series sums to `log W - g_K` on the disc. -/
theorem blockEq_an_kernel_hasSum {K : ℝ} (hK : 0 ≤ K) (h2 : BlockEqMayerHyp K)
    (h3 : BlockEqTreeIdHyp K) (h4 : BlockEqTreeSumHyp K) {s : ℂ}
    (hs : ‖s‖ < blockRed_radius K) :
    HasSum (fun m : ℕ ↦ (blockRed_kernelCoeff K m : ℂ) * s ^ m)
      (Complex.log (blockEq_an_W K s) - blockRed_g K s) := by
  have h := (blockEq_an_bder_hasSum hK h2 h3 hs).sub (h4 s hs)
  refine h.congr_fun fun m ↦ ?_
  unfold blockRed_kernelCoeff blockRed_bderCoeff
  push_cast
  ring

/-- `I_K = log W - g_K` on the disc `|s| < R_K`. -/
theorem blockEq_an_kernel_eq {K : ℝ} (hK : 0 ≤ K) (h2 : BlockEqMayerHyp K)
    (h3 : BlockEqTreeIdHyp K) (h4 : BlockEqTreeSumHyp K) {s : ℂ}
    (hs : ‖s‖ < blockRed_radius K) :
    blockRed_kernel K s = Complex.log (blockEq_an_W K s) - blockRed_g K s :=
  (blockEq_an_kernel_hasSum hK h2 h3 h4 hs).tsum_eq

/-- **Claim 1 (convergence), conditional form.** `B_K'`, `B_K` and `I_K` converge as ordinary
scalar power series on `|ρ| < a²/32`. -/
theorem blockEq_an_summable {K : ℝ} (hK : 0 ≤ K) (h2 : BlockEqMayerHyp K)
    (h3 : BlockEqTreeIdHyp K) (h4 : BlockEqTreeSumHyp K) {ρ : ℂ}
    (hρ : ‖ρ‖ < blockRed_radius K) :
    Summable (fun m : ℕ ↦ (blockRed_bderCoeff K m : ℂ) * ρ ^ m) ∧
      Summable (fun m : ℕ ↦
        ((blockRed_SZ K (m + 1) / (m + 2).factorial : ℝ) : ℂ) * ρ ^ (m + 2)) ∧
      Summable (fun m : ℕ ↦ (blockRed_kernelCoeff K m : ℂ) * ρ ^ m) :=
  ⟨(blockEq_an_bder_hasSum hK h2 h3 hρ).summable, blockEq_an_summable_bfun hK h2 h3 hρ,
    (blockEq_an_kernel_hasSum hK h2 h3 h4 hρ).summable⟩

/-- **Claim 1 (`B_K' = g_K + I_K`), conditional form.** -/
theorem blockEq_an_bder_eq_g_add_kernel {K : ℝ} (hK : 0 ≤ K) (h2 : BlockEqMayerHyp K)
    (h3 : BlockEqTreeIdHyp K) (h4 : BlockEqTreeSumHyp K) {ρ : ℂ}
    (hρ : ‖ρ‖ < blockRed_radius K) :
    blockRed_bder K ρ = blockRed_g K ρ + blockRed_kernel K ρ := by
  rw [blockEq_an_bder_eq hK h2 h3 hρ, blockEq_an_kernel_eq hK h2 h3 h4 hρ]
  ring

/-! ### Claim 2: the density equation -/

/-- For `|r| < R_K` the scalar density equation at `(z, r)` is `r = a z W(r)`:
`A_K⁶ (1-r)⁻⁵ exp I_K = exp(g_K + I_K) = exp(B_K') = W`. -/
theorem blockEq_an_densityEq_iff {K : ℝ} (hK : 0 ≤ K) (h2 : BlockEqMayerHyp K)
    (h3 : BlockEqTreeIdHyp K) (h4 : BlockEqTreeSumHyp K) {z r : ℂ}
    (hr : ‖r‖ < blockRed_radius K) :
    blockRed_DensityEq K z r ↔ r = (blockRed_act K : ℂ) * z * blockEq_an_W K r := by
  have e : blockRed_A K r ^ 6 / (1 - r) ^ 5 * Complex.exp (blockRed_kernel K r) =
      blockEq_an_W K r := by
    rw [← blockEq_exp_g hK hr, ← Complex.exp_add, blockEq_an_kernel_eq hK h2 h3 h4 hr,
      add_sub_cancel, Complex.exp_log (blockEq_an_W_ne_zero hK hr)]
  unfold blockRed_DensityEq
  rw [mul_div_assoc, mul_assoc, e]

/-- **Claim 2 (existence), conditional form.** For `|z| < a/64` the physical density
`ρ(z) = z F_K'(z)` solves the scalar equation. -/
theorem blockEq_an_density_physical {K : ℝ} (hK : 0 ≤ K) (h2 : BlockEqMayerHyp K)
    (h3 : BlockEqTreeIdHyp K) (h4 : BlockEqTreeSumHyp K) {z : ℂ}
    (hz : ‖z‖ < blockRed_act K / 64) :
    blockRed_DensityEq K z (blockEq_density K z) := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  have hane : (blockRed_act K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
  obtain ⟨hρ, -, hW⟩ := blockEq_an_W_density hK hz
  rw [blockEq_an_densityEq_iff hK h2 h3 h4 hρ, hW]
  unfold blockEq_density
  field_simp

/-- **Claim 2 (uniqueness), conditional form.** Two functions continuous at `0`, vanishing at
`0` and solving the scalar equation near `0` coincide near `0`. -/
theorem blockEq_an_density_unique {K : ℝ} (hK : 0 ≤ K) (h2 : BlockEqMayerHyp K)
    (h3 : BlockEqTreeIdHyp K) (h4 : BlockEqTreeSumHyp K) {r₁ r₂ : ℂ → ℂ}
    (h₁ : ContinuousAt r₁ 0) (h₂ : ContinuousAt r₂ 0) (h₁0 : r₁ 0 = 0) (h₂0 : r₂ 0 = 0)
    (e₁ : ∀ᶠ z in 𝓝 (0 : ℂ), blockRed_DensityEq K z (r₁ z))
    (e₂ : ∀ᶠ z in 𝓝 (0 : ℂ), blockRed_DensityEq K z (r₂ z)) :
    r₁ =ᶠ[𝓝 0] r₂ := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  have hR := blockEq_radius_pos K
  have hWc : ContDiffAt ℂ 1 (blockEq_an_W K) 0 :=
    ((blockEq_an_W_differentiableOn hK).analyticOnNhd isOpen_ball 0
      (mem_ball_self hR)).contDiffAt
  obtain ⟨L, t, ht, hL⟩ := hWc.exists_lipschitzOnWith
  have hnb : t ∩ ball (0 : ℂ) (blockRed_radius K) ∈ 𝓝 (0 : ℂ) :=
    inter_mem ht (ball_mem_nhds 0 hR)
  have hb1 : ∀ᶠ z in 𝓝 (0 : ℂ), r₁ z ∈ t ∩ ball (0 : ℂ) (blockRed_radius K) :=
    h₁.eventually (by rw [h₁0]; exact hnb)
  have hb2 : ∀ᶠ z in 𝓝 (0 : ℂ), r₂ z ∈ t ∩ ball (0 : ℂ) (blockRed_radius K) :=
    h₂.eventually (by rw [h₂0]; exact hnb)
  have hzs : ∀ᶠ z : ℂ in 𝓝 0, blockRed_act K * ‖z‖ * L < 1 / 2 := by
    have hc : ContinuousAt (fun z : ℂ ↦ blockRed_act K * ‖z‖ * (L : ℝ)) 0 := by fun_prop
    have h0 : (fun z : ℂ ↦ blockRed_act K * ‖z‖ * (L : ℝ)) 0 < 1 / 2 := by simp
    exact hc.eventually (gt_mem_nhds h0)
  filter_upwards [hb1, hb2, hzs, e₁, e₂] with z hz1 hz2 hz e1 e2
  rw [blockEq_an_densityEq_iff hK h2 h3 h4 (mem_ball_zero_iff.1 hz1.2)] at e1
  rw [blockEq_an_densityEq_iff hK h2 h3 h4 (mem_ball_zero_iff.1 hz2.2)] at e2
  have hd : r₁ z - r₂ z =
      (blockRed_act K : ℂ) * z * (blockEq_an_W K (r₁ z) - blockEq_an_W K (r₂ z)) := by
    linear_combination e1 - e2
  have hn : ‖r₁ z - r₂ z‖ ≤ blockRed_act K * ‖z‖ * L * ‖r₁ z - r₂ z‖ := by
    calc ‖r₁ z - r₂ z‖
        = blockRed_act K * ‖z‖ * ‖blockEq_an_W K (r₁ z) - blockEq_an_W K (r₂ z)‖ := by
          conv_lhs => rw [hd]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
      _ ≤ blockRed_act K * ‖z‖ * (L * ‖r₁ z - r₂ z‖) :=
          mul_le_mul_of_nonneg_left (hL.norm_sub_le hz1.1 hz2.1) (by positivity)
      _ = blockRed_act K * ‖z‖ * L * ‖r₁ z - r₂ z‖ := by ring
  have h0 : ‖r₁ z - r₂ z‖ ≤ 0 := by nlinarith [norm_nonneg (r₁ z - r₂ z)]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-! ### Claim 2: the Legendre form -/

/-- `B_K(0) = 0`. -/
theorem blockEq_an_bfun_zero (K : ℝ) : blockRed_bfun K 0 = 0 := by
  unfold blockRed_bfun
  simp

/-- `B_K` is differentiable on the disc with derivative `B_K'` (termwise differentiation). -/
theorem blockEq_an_bfun_hasDerivAt {K : ℝ} (hK : 0 ≤ K) (h2 : BlockEqMayerHyp K)
    (h3 : BlockEqTreeIdHyp K) {s : ℂ} (hs : ‖s‖ < blockRed_radius K) :
    HasDerivAt (blockRed_bfun K) (blockRed_bder K s) s := by
  obtain ⟨t, hst, htR⟩ := exists_between hs
  have ht0 : 0 < t := (norm_nonneg s).trans_lt hst
  have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have hsumt := (summable_nat_add_iff 1).2
    (blockEq_an_bder_hasSum hK h2 h3 (s := (t : ℂ)) (by rw [htn]; exact htR)).summable.norm
  have hu : Summable fun m : ℕ ↦ |blockRed_bderCoeff K (m + 1)| * t ^ (m + 1) := by
    refine hsumt.congr fun m ↦ ?_
    rw [norm_mul, norm_pow, htn, Complex.norm_real, Real.norm_eq_abs]
  have key := hasDerivAt_tsum_of_isPreconnected (t := ball (0 : ℂ) t) (y₀ := 0) (y := s)
    (g := fun (m : ℕ) (y : ℂ) ↦
      ((blockRed_SZ K (m + 1) / (m + 2).factorial : ℝ) : ℂ) * y ^ (m + 2))
    (g' := fun (m : ℕ) (y : ℂ) ↦ (blockRed_bderCoeff K (m + 1) : ℂ) * y ^ (m + 1)) hu
    isOpen_ball (convex_ball 0 t).isPreconnected (fun m y _ ↦ ?_) (fun m y hy ↦ ?_)
    (mem_ball_self ht0) (by simp [summable_zero]) (mem_ball_zero_iff.2 hst)
  · have e : ∑' m : ℕ, (blockRed_bderCoeff K (m + 1) : ℂ) * s ^ (m + 1) = blockRed_bder K s := by
      unfold blockRed_bder
      rw [(blockEq_an_bder_hasSum hK h2 h3 hs).summable.tsum_eq_zero_add]
      simp [blockEq_bderCoeff_zero]
    rw [e] at key
    exact key
  · have h := (hasDerivAt_pow (m + 2) y).const_mul
      ((blockRed_SZ K (m + 1) / (m + 2).factorial : ℝ) : ℂ)
    convert h using 1
    rw [blockEq_an_bderCoeff_succ, show m + 2 - 1 = m + 1 from rfl]
    push_cast
    ring
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg y) (mem_ball_zero_iff.1 hy).le _) (abs_nonneg _)

/-- The Legendre transform `P(ρ(z))`, `P(s) = s + B_K(s) - s B_K'(s)`, has derivative `F_K'(z)`
for `|z| < a/64`. -/
theorem blockEq_an_legendre_hasDerivAt {K : ℝ} (hK : 0 ≤ K) (h2 : BlockEqMayerHyp K)
    (h3 : BlockEqTreeIdHyp K) {z : ℂ} (hz : ‖z‖ < blockRed_act K / 64) :
    HasDerivAt (fun y ↦ blockEq_density K y + blockRed_bfun K (blockEq_density K y) -
      blockEq_density K y * blockRed_bder K (blockEq_density K y))
      (deriv (hfScalar K) z) z := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  have ha1 : blockRed_act K ≤ 1 := blockEq_act_le_one hK
  have hane : (blockRed_act K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
  have hz1 : ‖z‖ < 1 := by linarith
  have hR := blockEq_radius_pos K
  obtain ⟨hρ, -, hW⟩ := blockEq_an_W_density hK hz
  set dF := deriv (hfScalar K) with hdF
  -- derivatives of `F'` and of the density
  have hdFd : HasDerivAt dF (deriv dF z) z :=
    (hfScalar_analyticOnNhd hK z (mem_ball_zero_iff.2 hz1)).deriv.differentiableAt.hasDerivAt
  have hρd : HasDerivAt (blockEq_density K) (1 * dF z + z * deriv dF z) z :=
    (hasDerivAt_id z).mul hdFd
  have hdFne : dF z ≠ 0 := blockEq_deriv_hfScalar_ne_zero hK (by linarith)
  -- `B_K' = log W` near `ρ(z)`, hence differentiable there
  have hlogd : DifferentiableOn ℂ (fun s ↦ Complex.log (blockEq_an_W K s))
      (ball 0 (blockRed_radius K)) :=
    (blockEq_an_W_differentiableOn hK).clog fun s hs ↦
      blockEq_an_W_mem_slitPlane hK (mem_ball_zero_iff.1 hs)
  have hnb : ball (0 : ℂ) (blockRed_radius K) ∈ 𝓝 (blockEq_density K z) :=
    isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hρ)
  have hbev : blockRed_bder K =ᶠ[𝓝 (blockEq_density K z)] fun s ↦
      Complex.log (blockEq_an_W K s) := by
    filter_upwards [hnb] with s hs
    exact blockEq_an_bder_eq hK h2 h3 (mem_ball_zero_iff.1 hs)
  have hbd : HasDerivAt (blockRed_bder K)
      (deriv (fun s ↦ Complex.log (blockEq_an_W K s)) (blockEq_density K z))
      (blockEq_density K z) :=
    ((hlogd.differentiableAt hnb).hasDerivAt).congr_of_eventuallyEq hbev
  set b' := deriv (fun s ↦ Complex.log (blockEq_an_W K s)) (blockEq_density K z) with hb'
  -- the composite `B_K' ∘ ρ` is `log (F'/a)` near `z`
  have hcomp : HasDerivAt (fun y ↦ blockRed_bder K (blockEq_density K y))
      (b' * (1 * dF z + z * deriv dF z)) z := hbd.comp z hρd
  have hUnb : ball (0 : ℂ) (blockRed_act K / 64) ∈ 𝓝 z :=
    isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)
  have hcev : (fun y ↦ blockRed_bder K (blockEq_density K y)) =ᶠ[𝓝 z] fun y ↦
      Complex.log (dF y / (blockRed_act K : ℂ)) := by
    filter_upwards [hUnb] with y hy
    obtain ⟨hρy, -, hWy⟩ := blockEq_an_W_density hK (mem_ball_zero_iff.1 hy)
    rw [blockEq_an_bder_eq hK h2 h3 hρy, hWy]
  have hslit : dF z / (blockRed_act K : ℂ) ∈ Complex.slitPlane := by
    rw [← hW]
    exact blockEq_an_W_mem_slitPlane hK hρ
  have hlog : HasDerivAt (fun y ↦ Complex.log (dF y / (blockRed_act K : ℂ)))
      (deriv dF z / (blockRed_act K : ℂ) / (dF z / (blockRed_act K : ℂ))) z :=
    (hdFd.div_const _).clog hslit
  have hkey : b' * (1 * dF z + z * deriv dF z) =
      deriv dF z / (blockRed_act K : ℂ) / (dF z / (blockRed_act K : ℂ)) :=
    hcomp.unique (hlog.congr_of_eventuallyEq hcev)
  -- assemble
  have hB : HasDerivAt (fun y ↦ blockRed_bfun K (blockEq_density K y))
      (blockRed_bder K (blockEq_density K z) * (1 * dF z + z * deriv dF z)) z :=
    (blockEq_an_bfun_hasDerivAt hK h2 h3 hρ).comp z hρd
  have hQ := (hρd.add hB).sub (hρd.mul hcomp)
  convert hQ using 1
  have e : blockEq_density K z = z * dF z := rfl
  rw [e]
  have hk2 : b' * (1 * dF z + z * deriv dF z) * dF z = deriv dF z := by
    rw [hkey]
    field_simp
  linear_combination z * hk2

/-- **Claim 2 (Legendre form), conditional form.** For `|z| < a/64`,
`F_K(z) = ρ + B_K(ρ) - ρ B_K'(ρ)` with `ρ = z F_K'(z)`. -/
theorem blockEq_an_legendre {K : ℝ} (hK : 0 ≤ K) (h2 : BlockEqMayerHyp K)
    (h3 : BlockEqTreeIdHyp K) {z : ℂ} (hz : ‖z‖ < blockRed_act K / 64) :
    hfScalar K z = blockEq_density K z + blockRed_bfun K (blockEq_density K z) -
      blockEq_density K z * blockRed_bder K (blockEq_density K z) := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  have ha1 : blockRed_act K ≤ 1 := blockEq_act_le_one hK
  have hr : 0 < blockRed_act K / 64 := by positivity
  have hsub : ball (0 : ℂ) (blockRed_act K / 64) ⊆ ball 0 1 :=
    ball_subset_ball (by linarith)
  have hQd : ∀ y ∈ ball (0 : ℂ) (blockRed_act K / 64),
      HasDerivAt (fun y ↦ blockEq_density K y + blockRed_bfun K (blockEq_density K y) -
        blockEq_density K y * blockRed_bder K (blockEq_density K y))
        (deriv (hfScalar K) y) y := fun y hy ↦
    blockEq_an_legendre_hasDerivAt hK h2 h3 (mem_ball_zero_iff.1 hy)
  have h := isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℂ) (blockRed_act K / 64)).isPreconnected
    ((hfScalar_differentiableOn hK).mono hsub)
    (fun y hy ↦ (hQd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ ((hQd y hy).deriv).symm) (mem_ball_self hr)
    (by simp [hfScalar_zero hK, blockEq_density_zero, blockEq_an_bfun_zero])
  exact h (mem_ball_zero_iff.2 hz)

/-! ### Claim 3: global selection -/

/-- **Claim 3 (global selection and zero-field recovery), conditional form.** A holomorphic `G`
on the unit disc with `G(0) = 0` whose density `z G'(z)` obeys the scalar equation near `0` is
`F_K` on the whole disc, and recovers `ψ(K) = 3K + G(1⁻)`. -/
theorem blockEq_an_global_selection {K : ℝ} (hK : 0 ≤ K) (h2 : BlockEqMayerHyp K)
    (h3 : BlockEqTreeIdHyp K) (h4 : BlockEqTreeSumHyp K) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hG0 : G 0 = 0)
    (heq : ∀ᶠ z in 𝓝 (0 : ℂ), blockRed_DensityEq K z (z * deriv G z)) :
    Set.EqOn G (hfScalar K) (ball 0 1) ∧ isoPressure K = hfScalarZeroField K G := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  have hGa : AnalyticOnNhd ℂ G (ball 0 1) := hG.analyticOnNhd isOpen_ball
  have hFa := hfScalar_analyticOnNhd hK
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hc1 : ContinuousAt (fun z ↦ z * deriv G z) 0 :=
    continuousAt_id.mul (hGa 0 h0).deriv.continuousAt
  have hc2 : ContinuousAt (blockEq_density K) 0 :=
    (blockEq_density_differentiableAt hK (by simp)).continuousAt
  have hphys : ∀ᶠ z in 𝓝 (0 : ℂ), blockRed_DensityEq K z (blockEq_density K z) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (by positivity : 0 < blockRed_act K / 64)] with z hz
    exact blockEq_an_density_physical hK h2 h3 h4 (mem_ball_zero_iff.1 hz)
  have hev := blockEq_an_density_unique hK h2 h3 h4 hc1 hc2 (by simp)
    (blockEq_density_zero K) heq hphys
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), deriv G z = deriv (hfScalar K) z := by
    have h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv G z = deriv (hfScalar K) z := by
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hne
      exact mul_left_cancel₀ hne hz
    exact h.frequently
  have hderiv : Set.EqOn (deriv G) (deriv (hfScalar K)) (ball 0 1) :=
    hGa.deriv.eqOn_of_preconnected_of_frequently_eq hFa.deriv
      (convex_ball 0 1).isPreconnected h0 hfreq
  have hEq : Set.EqOn G (hfScalar K) (ball 0 1) :=
    isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℂ) 1).isPreconnected hG
      (hfScalar_differentiableOn hK) hderiv h0 (by rw [hG0, hfScalar_zero hK])
  exact ⟨hEq, (hfScalar_radial_of_eqOn hK hEq).2.1.symm⟩

end

end Ising3D
