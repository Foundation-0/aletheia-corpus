import Ising.Shared.Lattice.Coefficients.MixedDifference
import Ising.Shared.Lattice.Clusters.BoxFormula

/-!
# Coefficientwise thermodynamic limit on the diagonal
-/

open Filter Topology

namespace Ising3D

/-- The normalised coefficient of `m` in `log Z` of a box tends to the coefficient of `m` in the
free energy as all sides of the box tend to infinity. -/
theorem tendsto_coeff_logSeries_box_div (m : Fin 3 →₀ ℕ) :
    Tendsto (fun L : Fin 3 → ℕ ↦
      MvPowerSeries.coeff m (logSeries (bonds (box L))) / ((L 0 * L 1 * L 2 : ℕ) : ℚ))
      atTop (𝓝 (MvPowerSeries.coeff m htFreeEnergy)) := by
  obtain ⟨s, w, -, hsw⟩ := coeff_logSeries_box m
  rw [coeff_htFreeEnergy_eq_sum m s w hsw]
  have h : Tendsto (fun L : Fin 3 → ℕ ↦ ∑ e ∈ s, w e *
      ((∏ d, ((L d - e d : ℕ) : ℚ)) / ((L 0 * L 1 * L 2 : ℕ) : ℚ))) atTop
      (𝓝 (∑ e ∈ s, w e * 1)) :=
    tendsto_finsetSum s fun e _ ↦ (tendsto_prod_sub_div_box e).const_mul (w e)
  simp only [mul_one] at h
  refine h.congr fun L ↦ ?_
  rw [hsw, Finset.sum_div]
  simp only [mul_div_assoc]

/-- The `n`-th coefficient of the isotropic logarithm of a box, per site, tends to the `n`-th
coefficient of the isotropic series as all sides tend to infinity. -/
theorem tendsto_coeff_rename_logSeries_box (n : ℕ) :
    Tendsto (fun L : Fin 3 → ℕ ↦
      ((PowerSeries.coeff n (MvPowerSeries.rename (fun _ : Fin 3 ↦ ())
        (logSeries (bonds (box L))) : PowerSeries ℚ) : ℚ) : ℝ) /
          ((L 0 * L 1 * L 2 : ℕ) : ℝ))
      atTop (𝓝 ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)) := by
  have hq : Tendsto (fun L : Fin 3 → ℕ ↦
      (PowerSeries.coeff n (MvPowerSeries.rename (fun _ : Fin 3 ↦ ())
        (logSeries (bonds (box L))) : PowerSeries ℚ) : ℚ) / ((L 0 * L 1 * L 2 : ℕ) : ℚ))
      atTop (𝓝 (PowerSeries.coeff n isotropicSeries)) := by
    simp only [isotropicSeries,
      PowerSeries.coeff_def (s := Finsupp.single () n) (n := n) (by simp),
      MvPowerSeries.coeff_rename, Finset.sum_div]
    exact tendsto_finsetSum _ fun m _ ↦ tendsto_coeff_logSeries_box_div m
  refine ((Rat.continuous_coe_real.tendsto _).comp hq).congr fun L ↦ ?_
  simp only [Function.comp_apply, Rat.cast_div, Rat.cast_natCast]

end Ising3D
