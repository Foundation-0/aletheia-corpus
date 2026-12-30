module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationMetric
public import AbcConjecture.Foundations.HadamardValuedLattices.GeodesicLemmas

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Fil.FilGeometry
variable {L : Type*} [RkLat L]

theorem integrable_mul (x y : Fil L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (law2 x y) :=
  (memLp_fst x y).integrable_mul (memLp_snd x y)

theorem filtrationInner_self (x : Fil L) : filtrationInner x x = ∫ a, a ^ 2 ∂x.law := by
  rw [filtrationInner, law2_self, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem self_fst (x y : Fil L) : filtrationInner x x = ∫ p, p.1 ^ 2 ∂law2 x y := by
  rw [filtrationInner_self, ← map_fst_jointLaw x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem self_snd (x y : Fil L) : filtrationInner y y = ∫ p, p.2 ^ 2 ∂law2 x y := by
  rw [filtrationInner_self, ← map_snd_jointLaw x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integral_quadratic (x y : Fil L) (α β γ : ℝ) :
    ∫ p, (α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) ∂law2 x y = α * filtrationInner x x + β * filtrationInner y y + γ * filtrationInner x y := by
  have h₁ := (memLp_fst x y).integrable_sq.const_mul α
  have h₂ := (memLp_snd x y).integrable_sq.const_mul β
  have h₃ : Integrable (fun p : ℝ × ℝ => α * p.1 ^ 2 + β * p.2 ^ 2) (law2 x y) := h₁.add h₂
  rw [integral_add h₃ ((integrable_mul x y).const_mul γ), integral_add h₁ h₂, integral_const_mul,
    integral_const_mul, integral_const_mul, ← self_fst, ← self_snd, ← filtrationInner]

theorem dist_sq_filtrationInner (x y : Fil L) : dist x y ^ 2 = filtrationInner x x + filtrationInner y y - 2 * filtrationInner x y := by
  calc dist x y ^ 2 = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + -2 * (p.1 * p.2)) ∂law2 x y := by
        rw [dist_sq]; congr 1; ext p; ring
    _ = filtrationInner x x + filtrationInner y y - 2 * filtrationInner x y := by rw [integral_quadratic]; ring

theorem filtrationInner_scale (s t : ℝ≥0) (x y : Fil L) : filtrationInner (scale s x) (scale t y) = s * t * filtrationInner x y := by
  rw [filtrationInner, law2_scale, integral_map (by fun_prop) (by fun_prop), filtrationInner, ← integral_const_mul]
  congr 1; ext p; ring

theorem scale_one (x : Fil L) : scale 1 x = x := by ext a; simp [scale_step]

theorem scale_zero (x : Fil L) : scale 0 x = const 0 := by ext a; simp [scale_step]

theorem filtrationInner_scale_right (t : ℝ≥0) (x y : Fil L) : filtrationInner x (scale t y) = t * filtrationInner x y := by
  simpa [scale_one] using filtrationInner_scale 1 t x y

theorem filtrationInner_const_zero (x : Fil L) : filtrationInner x (const 0) = 0 := by
  simpa [scale_zero] using filtrationInner_scale_right 0 x x

theorem dist_const_zero_sq (x : Fil L) : dist x (const 0) ^ 2 = filtrationInner x x := by
  rw [dist_sq_filtrationInner, filtrationInner_const_zero, filtrationInner_const_zero]; ring

theorem filtrationInner_sum_sum (x y : Fil L) : filtrationInner (sum x y) (sum x y) = filtrationInner x x + filtrationInner y y + 2 * filtrationInner x y := by
  calc filtrationInner (sum x y) (sum x y) = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + 2 * (p.1 * p.2)) ∂law2 x y := by
        rw [filtrationInner_self, law_sum, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = filtrationInner x x + filtrationInner y y + 2 * filtrationInner x y := by rw [integral_quadratic]; ring

theorem filtrationInner_sum_right (x y : Fil L) : filtrationInner x (sum x y) = filtrationInner x x + filtrationInner x y := by
  calc filtrationInner x (sum x y) = ∫ p, (1 * p.1 ^ 2 + 0 * p.2 ^ 2 + 1 * (p.1 * p.2)) ∂law2 x y := by
        rw [filtrationInner, law2_sum, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = filtrationInner x x + filtrationInner x y := by rw [integral_quadratic]; ring

theorem hadamard : Hadamard (Fil L) := by
  have := complete (L := L)
  refine Hadamard.of_dense dense_finite_steps fun x hx y hy => ⟨scale (1 / 2) (sum x y), fun z _ => ?_⟩
  have superadd := finiteProduct_add_le_sum z hx hy
  rw [dist_sq_filtrationInner, dist_sq_filtrationInner, dist_sq_filtrationInner, dist_sq_filtrationInner, filtrationInner_scale, filtrationInner_scale_right, filtrationInner_sum_sum]
  push_cast
  linarith

theorem scale_mul (s t : ℝ≥0) (x : Fil L) : scale (s * t) x = scale s (scale t x) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_mul, scale_zero, scale_zero]
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · have pos : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
    rw [mul_zero, scale_zero, scale_step_of_ne hs, const_step, const_step]
    simp only [div_le_iff₀ pos, zero_mul]
  · rw [scale_step_of_ne (mul_ne_zero hs ht), scale_step_of_ne hs, scale_step_of_ne ht, NNReal.coe_mul, div_div]

theorem dist_scale (t : ℝ≥0) (x y : Fil L) : dist (scale t x) (scale t y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_sq_filtrationInner, dist_sq_filtrationInner, filtrationInner_scale, filtrationInner_scale, filtrationInner_scale]
  ring

theorem dist_scale_scale (s t : ℝ≥0) (x : Fil L) :
    dist (scale s x) (scale t x) = |(s:ℝ) - t| * dist x (const 0) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, dist_const_zero_sq, dist_sq_filtrationInner, filtrationInner_scale,
    filtrationInner_scale, filtrationInner_scale]
  ring

theorem dist_half_sum (x y : Fil L) : dist x (scale (1 / 2) (sum x y)) = 1 / 2 * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_sq_filtrationInner, dist_sq_filtrationInner, filtrationInner_scale, filtrationInner_scale_right,
    filtrationInner_sum_sum, filtrationInner_sum_right]
  push_cast
  ring

end Fil.FilGeometry
end AbcFoundations
