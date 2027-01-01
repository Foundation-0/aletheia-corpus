import Ising.PaperII.Pressure.Analyticity.HighTemperature
import Ising.PaperII.Pressure.TreeExpansion.Height

set_option autoImplicit false

/-!
# Paper II, Appendix C: the high-temperature cumulants on the paper's domain

Stage M proves (eq:ht-cumulants) and (eq:chi4-moments) for every radius at which the coefficients
`B_n(y)` are bounded (`p2M_chi_of_radius`, `p2M_chi_complex_of_radius`). Stage K proves the
paper's bound `|B_n(y)| ≤ 227ⁿ` for `|y| ≤ 3/2` (`p2K_B_norm_disk`). This file combines them: the
two formulas hold under the condition `227 |ξ₀| < 1` of Appendix C, l.11-13.
-/

namespace Ising3D

open Filter Topology

open Polynomial (aeval)

/-- **(eq:ht-cumulants) and (eq:chi4-moments) on the paper's domain**, real couplings: for `K ≥ 0`
with `227 ξ₀ < 1`, `ξ₀ = (1 - y)/4`, `y = e^{-4K}`,
`χ_2 = 1 + 2 Σ_{n ≥ 1} ξ₀^n B_n(y) = 1 + 2 𝓑(ξ₀, y)` and
`χ_4 = -2 - 4 Σ_{n ≥ 1} (3n + 1) ξ₀^n B_n(y) = -2 χ_2 - 12 ξ₀ ∂_ξ 𝓑(ξ₀, y)`. -/
theorem p2Z_ht_cumulants (K : ℝ) (hK : 0 ≤ K) (hξ : 227 * exAE_d K < 1) :
    (AnalyticAt ℝ (fun h : ℝ ↦ pressure (fun _ ↦ K) h) 0 ∧
      DifferentiableAt ℝ (exAG_AisoB (exAE_y K)) (exAE_d K) ∧
      (Summable fun n : ℕ ↦ |exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1))|) ∧
      Summable fun n : ℕ ↦ |(3 * ((n : ℝ) + 1) + 1) *
        (exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)))|) ∧
    (p2M_chi 2 K = 1 + 2 * ∑' n : ℕ, exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)) ∧
      p2M_chi 2 K = 1 + 2 * exAG_AisoB (exAE_y K) (exAE_d K)) ∧
    p2M_chi 4 K = -2 - 4 * ∑' n : ℕ, (3 * ((n : ℝ) + 1) + 1) *
        (exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1))) ∧
      p2M_chi 4 K = -2 * p2M_chi 2 K -
        12 * exAE_d K * deriv (exAG_AisoB (exAE_y K)) (exAE_d K) := by
  refine p2M_chi_of_radius K hK (1 / 227) 1 (by linarith) fun n ↦ ?_
  have hy0 : 0 < exAE_y K := Real.exp_pos _
  have hy1 : exAE_y K ≤ 1 := by
    rw [exAE_y, Real.exp_le_one_iff]
    linarith
  have h1 := p2K_B_norm_disk (n + 1) (exAE_y K : ℂ) (by
    rw [Complex.norm_real, Real.norm_of_nonneg hy0.le]
    linarith)
  have h2 : aeval (exAE_y K : ℂ) (exAE_B (n + 1)) =
      ((aeval (exAE_y K) (exAE_B (n + 1)) : ℝ) : ℂ) :=
    Polynomial.aeval_algebraMap_apply ℂ (exAE_y K) (exAE_B (n + 1))
  rw [h2, Complex.norm_real, Real.norm_eq_abs] at h1
  rw [one_div, inv_pow]
  exact mul_inv_le_one_of_le₀ h1 (by positivity)

/-- **(eq:ht-cumulants) and (eq:chi4-moments) on the paper's domain**, complex couplings: for
complex `K` with `|y| ≤ 3/2` and `227 |ξ₀| < 1`, `y = e^{-4K}`, `ξ₀ = (1 - y)/4` (in particular for
all `K` near `0`), the function (eq:field) is analytic in `h` at `h = 0` and its derivatives
`χ_2`, `χ_4` there are the displayed sums. -/
theorem p2Z_ht_cumulants_complex :
    (∀ᶠ K in 𝓝 (0 : ℂ), ‖Complex.exp (-4 * K)‖ ≤ 3 / 2 ∧
      227 * ‖(1 - Complex.exp (-4 * K)) / 4‖ < 1) ∧
    ∀ K y ξ₀ : ℂ, y = Complex.exp (-4 * K) → ξ₀ = (1 - y) / 4 → ‖y‖ ≤ 3 / 2 →
      227 * ‖ξ₀‖ < 1 →
      (AnalyticAt ℂ (p2M_PsiC K) 0 ∧ DifferentiableAt ℂ (p2M_calB y) ξ₀ ∧
        (Summable fun n : ℕ ↦ ‖ξ₀ ^ (n + 1) * aeval y (exAE_B (n + 1))‖) ∧
        Summable fun n : ℕ ↦ ‖(3 * ((n : ℂ) + 1) + 1) *
          (ξ₀ ^ (n + 1) * aeval y (exAE_B (n + 1)))‖) ∧
      (iteratedDeriv 2 (p2M_PsiC K) 0 =
          1 + 2 * ∑' n : ℕ, ξ₀ ^ (n + 1) * aeval y (exAE_B (n + 1)) ∧
        iteratedDeriv 2 (p2M_PsiC K) 0 = 1 + 2 * p2M_calB y ξ₀) ∧
      iteratedDeriv 4 (p2M_PsiC K) 0 = -2 - 4 * ∑' n : ℕ, (3 * ((n : ℂ) + 1) + 1) *
          (ξ₀ ^ (n + 1) * aeval y (exAE_B (n + 1))) ∧
        iteratedDeriv 4 (p2M_PsiC K) 0 = -2 * iteratedDeriv 2 (p2M_PsiC K) 0 -
          12 * ξ₀ * deriv (p2M_calB y) ξ₀ := by
  constructor
  · filter_upwards [p2M_ht_cumulants_complex.1] with K hK
    refine ⟨hK.1, ?_⟩
    have h0 := norm_nonneg ((1 - Complex.exp (-4 * K)) / 4)
    linarith [hK.2]
  intro K y ξ₀ hy hξ₀ hy2 hξ
  refine p2M_chi_complex_of_radius K y ξ₀ hy hξ₀ (1 / 227) 1 (by linarith) fun n ↦ ?_
  rw [one_div, inv_pow]
  exact mul_inv_le_one_of_le₀ (p2K_B_norm_disk (n + 1) y hy2) (by positivity)

end Ising3D
