import Ising.PaperI.Arithmetic.MahlerMeasure.MahlerTorus

/-!
# The logarithmic Mahler measure of `L - κ` for `κ > 6`

For the step polynomial `L(θ) = Σ_i 2 cos(2πθ_i)` (`combR_mahlerL`) we have `|L| ≤ 6`, so for
`κ > 6` the logarithm `log |L - κ| = log κ + log(1 - L/κ) = log κ - Σ_{m ≥ 1} (L/κ)^m / m`
converges uniformly on the cube `[0,1]³`, which has volume `1`. Integrating termwise with the
moments `∫ L^m = u_m` (`combR_mahler_integral_pow`) gives (`combR_mahler_integral_log`)

`∫_{[0,1]³} log |L(θ) - κ| dθ = log κ - Σ_{m ≥ 1} u_m / (m κ^m)`.
-/

open MeasureTheory

namespace Ising3D

/-- The simple cubic step polynomial on the torus: `L(θ) = Σ_i 2 cos(2πθ_i)`. -/
noncomputable def combR_mahlerL (θ : Fin 3 → ℝ) : ℝ := ∑ i, 2 * Real.cos (2 * Real.pi * θ i)

/-- `|L(θ)| ≤ 6`. -/
theorem combR_mahlerL_abs_le (θ : Fin 3 → ℝ) : |combR_mahlerL θ| ≤ 6 := by
  unfold combR_mahlerL
  calc |∑ i, 2 * Real.cos (2 * Real.pi * θ i)| ≤ ∑ i, |2 * Real.cos (2 * Real.pi * θ i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_two]
        linarith [Real.abs_cos_le_one (2 * Real.pi * θ i)]
    _ = 6 := by norm_num

/-- The step polynomial is continuous. -/
theorem combR_mahlerL_continuous : Continuous combR_mahlerL := by
  unfold combR_mahlerL
  fun_prop

/-- The unit cube has volume `1`. -/
theorem combR_mahler_cube_volume : volume combR_mahlerCube = 1 := by
  rw [combR_mahlerCube, volume_pi_pi]
  simp [Real.volume_Icc]

/-- Lebesgue measure on the unit cube is a probability measure. -/
theorem combR_mahler_isProbabilityMeasure :
    IsProbabilityMeasure (volume.restrict combR_mahlerCube) :=
  ⟨by rw [Measure.restrict_apply_univ, combR_mahler_cube_volume]⟩

/-- **The Mahler measure of `L - κ`**: for `κ > 6`,
`∫_{[0,1]³} log |L(θ) - κ| dθ = log κ - Σ_{m ≥ 0} u_{m+1} / ((m + 1) κ^{m+1})`. -/
theorem combR_mahler_integral_log (κ : ℝ) (hκ : 6 < κ) :
    ∫ θ in combR_mahlerCube, Real.log |combR_mahlerL θ - κ| =
      Real.log κ - ∑' m : ℕ, (cubicReturn (m + 1) : ℝ) / (((m : ℝ) + 1) * κ ^ (m + 1)) := by
  have := combR_mahler_isProbabilityMeasure
  have hκ0 : 0 < κ := by linarith
  have hK : IsCompact combR_mahlerCube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hx : ∀ θ, |combR_mahlerL θ / κ| ≤ 6 / κ := fun θ ↦ by
    rw [abs_div, abs_of_pos hκ0]
    exact div_le_div_of_nonneg_right (combR_mahlerL_abs_le θ) hκ0.le
  have h6 : 6 / κ < 1 := (div_lt_one hκ0).2 hκ
  have hpos : ∀ θ, 0 < 1 - combR_mahlerL θ / κ := fun θ ↦ by
    linarith [(abs_lt.1 ((hx θ).trans_lt h6)).2]
  set g : ℕ → (Fin 3 → ℝ) → ℝ := fun m θ ↦ (combR_mahlerL θ / κ) ^ (m + 1) / (m + 1) with hg
  have hsum : ∀ θ, HasSum (fun m ↦ g m θ) (-Real.log (1 - combR_mahlerL θ / κ)) := fun θ ↦
    Real.hasSum_pow_div_log_of_abs_lt_one ((hx θ).trans_lt h6)
  have hpt : ∀ θ, Real.log |combR_mahlerL θ - κ| = Real.log κ - ∑' m, g m θ := by
    intro θ
    rw [(hsum θ).tsum_eq, sub_neg_eq_add]
    have h1 : |combR_mahlerL θ - κ| = κ * (1 - combR_mahlerL θ / κ) := by
      rw [abs_of_neg (by linarith [(abs_le.1 (combR_mahlerL_abs_le θ)).2])]
      field_simp
      ring
    rw [h1, Real.log_mul hκ0.ne' (hpos θ).ne']
  have hint : ∀ m, Integrable (g m) (volume.restrict combR_mahlerCube) := fun m ↦
    ContinuousOn.integrableOn_compact hK (Continuous.continuousOn (by
      simp only [hg]
      have := combR_mahlerL_continuous
      fun_prop))
  have hgm : ∀ m, ∫ θ in combR_mahlerCube, g m θ =
      (cubicReturn (m + 1) : ℝ) / (((m : ℝ) + 1) * κ ^ (m + 1)) := by
    intro m
    simp only [hg, div_pow]
    rw [integral_div, integral_div]
    unfold combR_mahlerL
    rw [combR_mahler_integral_pow]
    rw [div_div, mul_comm]
  have hnorm : ∀ m, ∫ θ in combR_mahlerCube, ‖g m θ‖ ≤ (6 / κ) ^ (m + 1) := by
    intro m
    calc ∫ θ in combR_mahlerCube, ‖g m θ‖ ≤ ∫ _θ in combR_mahlerCube, (6 / κ) ^ (m + 1) :=
          integral_mono (hint m).norm (integrable_const _) fun θ ↦ by
            have h1 : |(m : ℝ) + 1| = (m : ℝ) + 1 := abs_of_pos (by positivity)
            rw [hg, Real.norm_eq_abs, abs_div, abs_pow, h1, div_le_iff₀ (by positivity)]
            have h2 : |combR_mahlerL θ / κ| ^ (m + 1) ≤ (6 / κ) ^ (m + 1) :=
              pow_le_pow_left₀ (abs_nonneg _) (hx θ) _
            have h3 : (0 : ℝ) ≤ (6 / κ) ^ (m + 1) := by positivity
            nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      _ = (6 / κ) ^ (m + 1) := by simp
  have hsummable : Summable fun m ↦ ∫ θ in combR_mahlerCube, ‖g m θ‖ := by
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun θ ↦ norm_nonneg _) hnorm ?_
    have := (summable_geometric_of_lt_one (by positivity) h6).mul_left (6 / κ)
    simpa only [pow_succ, mul_comm] using this
  have hHas := hasSum_integral_of_summable_integral_norm hint hsummable
  have hcont : Continuous fun θ ↦ ∑' m, g m θ := by
    have : (fun θ ↦ ∑' m, g m θ) = fun θ ↦ -Real.log (1 - combR_mahlerL θ / κ) :=
      funext fun θ ↦ (hsum θ).tsum_eq
    rw [this]
    have := combR_mahlerL_continuous
    exact (Continuous.log (by fun_prop) fun θ ↦ (hpos θ).ne').neg
  simp_rw [hpt]
  rw [integral_sub (integrable_const _)
    (ContinuousOn.integrableOn_compact hK hcont.continuousOn), integral_const, ← hHas.tsum_eq]
  simp only [hgm, probReal_univ, one_smul]

end Ising3D
