import Ising.Shared.Consequences.DifferentialEquations.BivariateObstruction
import Ising.Shared.Anisotropic.DifferentialEquations.ExpCore

/-!
# No algebraic differential equation for `e^F`: statement C25 of `Challenge_full.lean`

`exp F`, for the equal-transverse germ `F(q, u) = f(q, u, u) = Σ_n T_n(q) uⁿ` of the anisotropic
high-temperature free energy, satisfies no algebraic differential equation over `ℂ(q, u)`.

The one lattice input beyond the pole structure `transversePoles_holds` of the coefficients `T_n`
is `T_0 = 0`, i.e. `f(q, 0, 0) = 0` (`adeExp_transverseCoeff_zero`): by the strip formula
`transverseCoeff_eq_strip`, `T_0` is a signed sum of the `(0, 0)`-slices of the logarithms of
the limiting strip ratios, and these ratios have `(0, 0)`-slice `1`
(`slice_stripRatio_zero_zero`). Then the layers of `exp F` are `T_n` plus polynomials in the
`T_m`, `m < n`, so they have the same fresh poles at the primitive roots of unity as the `T_n`,
and `adeExp_not_satisfiesADE₂_of_fresh_poles` (file `ADEExpCore.lean`) applies.
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-- The limiting strip ratio minus `1` has vanishing `(0, 0)`-slice. -/
theorem adeExp_slice_stripRatio_sub_one (W W' : ℕ) : slice (stripRatio W W' - 1) 0 0 = 0 := by
  ext a
  rw [coeff_slice, map_sub, ← coeff_slice, ← coeff_slice, slice_stripRatio_zero_zero,
    slice_one_zero_zero, sub_self, map_zero]

/-- The logarithm of the limiting strip ratio has vanishing `(0, 0)`-slice. -/
theorem adeExp_slice_log_stripRatio (W W' : ℕ) :
    slice ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) 0 0 = 0 := by
  have hY0 : MvPowerSeries.constantCoeff (stripRatio W W' - 1) = 0 := by
    rw [map_sub, constantCoeff_stripRatio, map_one, sub_self]
  rw [slice_log_subst_eq_sum hY0 (adeExp_slice_stripRatio_sub_one W W')]
  simp

/-- `T_0 = 0`: the equal-transverse germ vanishes at `u = 0`, i.e. `f(q, 0, 0) = 0`. -/
theorem adeExp_transverseCoeff_zero : transverseCoeff 0 = 0 := by
  have hev : evenContract 0 = 0 := by
    ext a
    rw [coeff_evenContract, map_zero, map_zero]
  rw [transverseCoeff_eq_strip 0 0 le_rfl]
  simp only [mul_zero, transSlice_zero, adeExp_slice_log_stripRatio, hev, Finset.sum_const_zero]

/-- The layer `0` of the complexified equal-transverse germ vanishes. -/
theorem adeExp_uLayer_zero_map_equalTransverse :
    uLayer 0 (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse) = 0 := by
  rw [uLayer_map_equalTransverse, adeExp_transverseCoeff_zero, map_zero]

/-- **C25** (Theorem A45 (N1), "the same holds for `e^F`"). -/
theorem exp_equalTransverse_no_ADE :
    ¬ SatisfiesADE₂
      ((PowerSeries.exp ℂ).subst (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) := by
  have hpole := transversePoles_holds
  refine adeExp_not_satisfiesADE₂_of_fresh_poles _ adeExp_uLayer_zero_map_equalTransverse
    (fun n ↦ ?_) fun r₀ ↦ ?_
  · obtain ⟨R, hR⟩ := ade_transverseCoeff_rational n
    rw [uLayer_map_equalTransverse]
    exact ade_map_mem_ratSeriesC hR
  · obtain ⟨r, hr₀, hr⟩ := Nat.exists_infinite_primes r₀
    refine ⟨r, hr₀, hr, fun ζ hζ ↦ ⟨fun m hm ↦ ?_, ?_⟩⟩
    · obtain ⟨R, hR⟩ := ade_transverseCoeff_rational m
      rw [uLayer_map_equalTransverse, ade_map_mem_regSeries_iff hR]
      exact (hpole r hr ζ hζ).1 m hm R hR
    · obtain ⟨R, hR⟩ := ade_transverseCoeff_rational (2 * r - 1)
      rw [uLayer_map_equalTransverse, ade_map_mem_regSeries_iff hR]
      exact (hpole r hr ζ hζ).2 R hR

end Ising3D
