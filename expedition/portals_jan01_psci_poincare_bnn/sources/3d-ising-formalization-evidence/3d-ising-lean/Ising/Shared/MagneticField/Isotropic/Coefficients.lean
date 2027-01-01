import Ising.Shared.MagneticField.Isotropic.Geometry
import Ising.Shared.LowTemperature.Expansion.Coeff
import Ising.Shared.MagneticField.Isotropic.GasLimit

/-!
# The isotropic model in a field: the formal coefficients (locked statements)

`log Ξ_L` is the formal Mayer series of the gas of minus sets with weight `μ^{|S|} w^{|∂S|/2}`.
In the Möbius (cluster-weight) form of `LowTGasBasic`, `log Ξ_L = Σ_{T ⊆ Λ_L} w(T)`; a cluster
contributing to `μ^n w^m` has at most `n` sites and is connected, so up to translation there are
finitely many, and `L^{-3} [μ^n w^m] log Ξ_L` converges. A product of `k ≥ 2` set weights with
total exponent `(n, m)` has `27 n² < m³` strictly (strict superadditivity of `x^{3/2}`), so at
`(n, m) = (k³, 3k²)` only single sets contribute, each with coefficient `1`, and the cube is one
of them.

The proofs port the low-temperature development: the Möbius form `log Ξ_L = Σ_{T ⊆ Λ_L} w(T)`
(`IsoFldGasBasic`), the locality, support and top-coefficient properties of `w`
(`IsoFldGasDegree`), and the grouping into translation classes with the placement limit
(`IsoFldGasLimit`).
-/

open Filter Topology

namespace Ising3D

/-- **Coefficient limit.** `L^{-3} [μ^n w^m] log Ξ_L` converges to the corresponding coefficient
of `f`. -/
theorem isoFld_coeff_tendsto (e : Fin 2 →₀ ℕ) :
    Tendsto (fun L : ℕ ↦ ((MvPowerSeries.coeff e (isoFld_logXi L) / (L : ℚ) ^ 3 : ℚ) : ℝ)) atTop
      (𝓝 ((MvPowerSeries.coeff e isoFld_freeEnergy : ℚ) : ℝ)) := by
  rw [isoFldM_coeff_freeEnergy]
  exact isoFldM_tendsto_real e

/-- **Coefficient law.** A monomial `μ^n w^m` of `f` has `n ≥ 1` and `27 n² ≤ m³`, and the
coefficient of `μ^{k³} w^{3k²}` is at least `1` for every `k ≥ 1`. So `f = Σ_m B_m(μ) w^m` with
`deg B_m ≤ (m/3)^{3/2}` and equality for `m = 3k²`. -/
theorem isoFld_coeff_law :
    (∀ n m : ℕ, MvPowerSeries.coeff (lowT_mono n m) isoFld_freeEnergy ≠ 0 →
        1 ≤ n ∧ 27 * n ^ 2 ≤ m ^ 3) ∧
      ∀ k : ℕ, 1 ≤ k →
        1 ≤ MvPowerSeries.coeff (lowT_mono (k ^ 3) (3 * k ^ 2)) isoFld_freeEnergy := by
  refine ⟨fun n m h ↦ ?_, fun k hk ↦ ?_⟩
  · by_contra hnot
    apply h
    rw [isoFldM_coeff_freeEnergy]
    exact isoFldM_lim_eq_zero (by simpa using hnot)
  · rw [isoFldM_coeff_freeEnergy]
    exact isoFldM_one_le_lim_top hk

end Ising3D
