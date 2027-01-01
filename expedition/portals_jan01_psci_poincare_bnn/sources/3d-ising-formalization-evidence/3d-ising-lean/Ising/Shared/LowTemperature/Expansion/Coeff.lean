import Ising.Shared.LowTemperature.Expansion.Geom
import Ising.Shared.LowTemperature.Expansion.GasLimit
import Ising.Shared.LowTemperature.Expansion.CoeffRect

/-!
# The low-temperature obstruction: the formal coefficients (`LT-SPIN-GAS`, `LT-FORMAL-MAYER`,
`LT-CLUSTER-LOCALITY`, `LT-COEFFICIENT-LIMIT`, `LT-EXACT-DEGREE`)

`log Ξ_L` is the formal Mayer series of the gas of connected minus sets (spin polymers, weight
`q^{A(γ)} u^{B(γ)}`, incompatible when they overlap or touch). At order `u^m` only tuples of at
most `⌊m/2⌋` polymers with connected union of at most `d(m)` sites contribute; up to translation
there are finitely many, each with `∏_i max(L - s_i, 0)` placements in `Λ_L`. Hence
`L^{-3} [q^a u^m] log Ξ_L` converges, to the coefficient of a polynomial `a_m(q)` of degree
`d(m)`, whose top coefficient comes only from the balanced planar rectangles: `1` for even `m`
(one class), `2` for odd `m` (two classes).

The proofs use the equivalent Möbius (cluster-weight) form of the Mayer series:
`log Ξ_L = Σ_{T ⊆ Λ_L} w(T)` (`LowTGasBasic`), with the locality, support and top-coefficient
properties of `w` (`LowTGasDegree`), the grouping into translation classes and the placement
limit (`LowTGasLimit`), and the count of the extremal rectangles (`LowTCoeffRect`).
-/

open Filter Topology

namespace Ising3D

/-- **Coefficient limit.** `L^{-3} [q^a u^m] log Ξ_L` converges to the corresponding coefficient
of `f`. -/
theorem lowT_coeff_tendsto (e : Fin 2 →₀ ℕ) :
    Tendsto (fun L : ℕ ↦ ((MvPowerSeries.coeff e (lowT_logXi L) / (L : ℚ) ^ 3 : ℚ) : ℝ)) atTop
      (𝓝 ((MvPowerSeries.coeff e lowT_freeEnergy : ℚ) : ℝ)) := by
  rw [lowTM_coeff_freeEnergy]
  exact lowTM_tendsto_real e

/-- **Exact coefficient law.** `f = Σ_{m ≥ 2} a_m(q) uᵐ` with `deg_q a_m ≤ d(m)` and
`[q^{d(m)}] a_m = 1` for even `m`, `2` for odd `m` (so `deg_q a_m = d(m)`). -/
theorem lowT_coeff_law :
    (∀ a m : ℕ, MvPowerSeries.coeff (lowT_mono a m) lowT_freeEnergy ≠ 0 →
        2 ≤ m ∧ a ≤ lowT_d m) ∧
      ∀ m : ℕ, 2 ≤ m → MvPowerSeries.coeff (lowT_mono (lowT_d m) m) lowT_freeEnergy =
        if Even m then 1 else 2 := by
  refine ⟨fun a m h ↦ ?_, fun m hm ↦ by rw [lowTM_coeff_freeEnergy, lowTM_lim_top m hm]⟩
  by_contra hnot
  apply h
  rw [lowTM_coeff_freeEnergy, lowTM_lim]
  refine Finset.sum_eq_zero fun T₀ _ ↦ lowTM_coeff_w_eq_zero_of_not T₀ ?_
  simpa using hnot

end Ising3D
