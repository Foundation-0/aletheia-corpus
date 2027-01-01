import Ising.Shared.MagneticField.Planar.Definitions
import Ising.Shared.LowTemperature.Expansion.Coeff
import Ising.Shared.LowTemperature.Expansion.Normalize
import Ising.Shared.MagneticField.Planar.Limit
import Ising.Shared.MagneticField.Planar.Norm

/-!
# The two-dimensional model in a field: normalisation and formal coefficients (locked statements)

For a subset `S` of one plane `x = x₀`, `lowT_A S = |S|` (every site has its two bonds in the
direction `x` on the boundary). So `Ξ_L` of the square is the sub-region polynomial
`lowTM_poly` of `LowTGasBasic` for the square, with `q = μ`, and `log Ξ_L` is the sum of the
cluster weights `lowTM_w T` over the subsets `T` of the square. Up to translations of the plane
there are finitely many clusters contributing to a monomial, each with about `L²` placements, so
`L^{-2} [μ^a w^m] log Ξ_L` converges. The support and the top coefficients are those of
`lowT_coeff_law`: the extremal sets of the three-dimensional low-temperature problem are planar
(balanced rectangles in a plane `x = x₀`).
-/

open Filter Topology

namespace Ising3D

/-- **Normalisation.** The plus-boundary partition function of the square lattice model with
coupling `K` and field `h` is `exp(2K(L² + L) + hL²) Ξ_L(e^{-2h}, e^{-4K})`. -/
theorem planeFld_normalization (L : ℕ) (hL : 1 ≤ L) (K h : ℝ) :
    planeFld_Z L K h = Real.exp (2 * K * ((L : ℝ) ^ 2 + (L : ℝ)) + h * (L : ℝ) ^ 2) *
      MvPolynomial.eval ![Real.exp (-2 * h), Real.exp (-4 * K)]
        (MvPolynomial.map (Int.castRingHom ℝ) (planeFld_Xi L)) :=
  planeFldM_normalization L hL K h

/-- **Coefficient limit.** `L^{-2} [μ^a w^m] log Ξ_L` converges to the corresponding coefficient
of `f`. -/
theorem planeFld_coeff_tendsto (e : Fin 2 →₀ ℕ) :
    Tendsto (fun L : ℕ ↦ ((MvPowerSeries.coeff e (planeFld_logXi L) / (L : ℚ) ^ 2 : ℚ) : ℝ))
      atTop (𝓝 ((MvPowerSeries.coeff e planeFld_freeEnergy : ℚ) : ℝ)) := by
  rw [planeFldM_coeff_freeEnergy]
  exact planeFldM_tendsto_real e

/-- **Exact coefficient law.** `f = Σ_{m ≥ 2} B_m(μ) w^m` with `deg B_m ≤ ⌊m²/4⌋` and
`[μ^{⌊m²/4⌋}] B_m = 1` for even `m`, `2` for odd `m` (the balanced rectangles with half-perimeter
`m`). -/
theorem planeFld_coeff_law :
    (∀ a m : ℕ, MvPowerSeries.coeff (lowT_mono a m) planeFld_freeEnergy ≠ 0 →
        2 ≤ m ∧ a ≤ lowT_d m) ∧
      ∀ m : ℕ, 2 ≤ m → MvPowerSeries.coeff (lowT_mono (lowT_d m) m) planeFld_freeEnergy =
        if Even m then 1 else 2 := by
  refine ⟨fun a m h ↦ ?_, fun m hm ↦ by rw [planeFldM_coeff_freeEnergy, planeFldM_lim_top m hm]⟩
  by_contra hnot
  exact h (by rw [planeFldM_coeff_freeEnergy, planeFldM_lim_eq_zero (by simpa using hnot)])

end Ising3D
