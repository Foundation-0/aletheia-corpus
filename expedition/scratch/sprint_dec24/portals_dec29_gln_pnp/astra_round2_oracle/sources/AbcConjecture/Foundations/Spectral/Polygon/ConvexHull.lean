module

public import AbcConjecture.Foundations.Tiling.SupportFunction.CircleIntegrals

@[expose] public section

open Finset Real
noncomputable section
namespace AbcFoundations.Spectral.Polygon
open Tiling Tiling.SupportFunction

private theorem exists_angle (f : E2 →L[ℝ] ℝ) : ∃ r θ : ℝ, 0 ≤ r ∧ ∀ p, f p = r * dirForm θ p := by
  let z : ℂ := ⟨f !₂[1, 0], f !₂[0, 1]⟩
  refine ⟨‖z‖, z.arg, norm_nonneg z, fun p => ?_⟩
  have hp : p = p 0 • !₂[1, 0] + p 1 • !₂[0, 1] := by
    ext i
    fin_cases i <;> simp
  have h0 : ‖z‖ * cos z.arg = f !₂[1, 0] := Complex.norm_mul_cos_arg z
  have h1 : ‖z‖ * sin z.arg = f !₂[0, 1] := Complex.norm_mul_sin_arg z
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul, ← h0, ← h1, dirForm, smul_eq_mul, smul_eq_mul]
  ring

theorem mem_convexHull_of_dirForm {K : Set E2} (hK : K.Finite) {p : E2}
    (h : ∀ θ, ∃ q ∈ K, dirForm θ p ≤ dirForm θ q) : p ∈ convexHull ℝ K := by
  by_contra hp
  obtain ⟨f, u, hf, hu⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ K) (hK.isCompact_convexHull ℝ).isClosed hp
  obtain ⟨r, θ, hr, hθ⟩ := exists_angle f
  obtain ⟨q, hq, hpq⟩ := h θ
  have := hf q (subset_convexHull ℝ K hq)
  rw [hθ] at this hu
  linarith [mul_le_mul_of_nonneg_left hpq hr]

theorem continuous_variation (n : ℕ) (e : ℕ → E2) : Continuous fun θ => ∑ i ∈ range n, |dirForm θ (e i)| :=
  continuous_finsetSum _ fun i _ => (continuous_dirForm (e i)).abs

theorem integral_variation (n : ℕ) (e : ℕ → E2) :
    ∫ θ in (0 : ℝ)..0 + π, ∑ i ∈ range n, |dirForm θ (e i)| = 2 * ∑ i ∈ range n, ‖e i‖ := by
  rw [intervalIntegral.integral_finsetSum fun i _ => (continuous_dirForm (e i)).abs.intervalIntegrable _ _, mul_sum]
  exact sum_congr rfl fun i _ => integral_abs_dirForm (e i) 0

theorem continuous_width {K : Set E2} (hK : Bornology.IsBounded K) :
    Continuous fun θ => supp K θ + supp K (θ + π) :=
  (continuous_supp hK).add ((continuous_supp hK).comp (continuous_add_const π))

theorem length_le_of_variation_le {K : Set E2} (hK : Bornology.IsBounded K) {n : ℕ} {e : ℕ → E2}
    (h : ∀ φ, ∑ i ∈ range n, |dirForm φ (e i)| ≤ 2 * (supp K φ + supp K (φ + π))) :
    ∑ i ∈ range n, ‖e i‖ ≤ 2 * HalfPerimeter K := by
  have hint := integral_mono_cont (a := 0) (b := 0 + π) (by linarith [pi_pos]) (continuous_variation n e)
    (continuous_const.fun_mul (continuous_width hK)) fun θ _ => h θ
  rw [integral_variation, intervalIntegral.integral_const_mul, ← two_mul_halfPerimeter_eq_integral_width hK] at hint
  linarith

theorem le_length_of_le_variation {K : Set E2} (hK : Bornology.IsBounded K) {n : ℕ} {e : ℕ → E2} {δ : ℝ}
    (h : ∀ φ, 2 * (supp K φ + supp K (φ + π)) ≤ ∑ i ∈ range n, |dirForm φ (e i)| + δ) :
    2 * HalfPerimeter K ≤ ∑ i ∈ range n, ‖e i‖ + π * δ / 2 := by
  have hint := integral_mono_cont (a := 0) (b := 0 + π) (by linarith [pi_pos])
    (continuous_const.fun_mul (continuous_width hK)) ((continuous_variation n e).fun_add continuous_const)
    fun θ _ => h θ
  rw [intervalIntegral.integral_add ((continuous_variation n e).intervalIntegrable _ _) intervalIntegrable_const,
    integral_variation, intervalIntegral.integral_const_mul, ← two_mul_halfPerimeter_eq_integral_width hK,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  linarith

end AbcFoundations.Spectral.Polygon
