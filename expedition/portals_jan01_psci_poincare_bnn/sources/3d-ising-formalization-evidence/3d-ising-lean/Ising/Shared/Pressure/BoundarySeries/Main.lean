import Ising.Shared.Consequences.Correlations.LeeYang
import Ising.Shared.Consequences.Correlations.LeeYangMeasure
import Ising.Shared.Pressure.BoundarySeries.Limit

/-!
# The boundary series: the zero-field pressure is the sum of its high-field series

The pressure in a field `h > 0` is `3K + h + Σ_n b_n(K) e^{-2hn}` with the Mayer coefficients
`b_n(K) = mayerCoeff n K` (`fieldPressureSeries_eq_pressure`). This file proves the endpoint
result (theorem BS of the constructive pressure handoff of 2026-11-29): the series converges
at the boundary point `e^{-2h} = 1` of the Lee–Yang disc, in the ordinary sense, to the
zero-field pressure, with an explicit rate that is uniform in the coupling:

`|ψ(K) - 3K - Σ_{n ≤ N} b_n(K)| ≤ (H_N + log 2) / N`, `H_N = 1 + 1/2 + ⋯ + 1/N`.

The convergence is conditional in general (`|b_n| ≤ 1/n` is the only size information), so the
statement is about the ordered partial sums.

Proof. The estimate is first proved in finite volume, uniformly in the region
(`boundarySeries_finite_volume`, `boundarySeries_box_error`): the zeros `c_i` of `Ξ_Λ` lie on
the unit circle, `log Ξ_Λ(1) = Σ_i log ‖1 - c_i‖`, and positivity of the coefficients of `Ξ_Λ`
bounds the averaged Poisson kernel of the zeros by `1` (`BoundarySeriesRoots`); hence at most
`|Λ| t` zeros have chord `‖1 - c_i‖ ≤ t`, and a decreasing-kernel domination gives
`Σ_i 1/‖1 - r c_i‖ ≤ |Λ| r^{-1/2} log (2/(1 - r))` (`BoundarySeriesDomination`); integrating the
Taylor remainder of `log (1 - z)` over the radius (`BoundarySeriesKernel`, `BoundarySeriesBound`)
gives the bound. Only finitely many coefficients enter, so it passes to the limit over boxes
(`BoundarySeriesLimit`).
-/

open Filter Topology

namespace Ising3D

/-- **Boundary series, error bound.** For every `K ≥ 0` and `N ≥ 1`,
`|ψ(K) - 3K - Σ_{n=1}^{N} b_n(K)| ≤ (H_N + log 2) / N`. -/
theorem mayerCoeff_partialSum_error (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : 1 ≤ N) :
    |isoPressure K - 3 * K - ∑ n ∈ Finset.Icc 1 N, mayerCoeff n K| ≤
      ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) + Real.log 2) / N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h := boundarySeries_limit_le K hK (fun _ ↦ 1) (M + 1) 0
    (((∑ n ∈ Finset.range (M + 1), 1 / ((n : ℝ) + 1)) + Real.log 2) / (M + 1))
    (fun Λ hΛ ↦ by simpa using boundarySeries_finite_volume Λ hΛ K hK M)
  rw [boundarySeries_sum_Icc_eq_sum_range, boundarySeries_sum_Icc_eq_sum_range]
  simpa using h

/-- **Boundary series.** For every `K ≥ 0` the ordered partial sums of the high-field series
at the boundary point converge to the zero-field pressure:
`ψ(K) = 3K + lim_N Σ_{n=1}^{N} b_n(K)`. -/
theorem tendsto_mayerCoeff_partialSum (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, mayerCoeff n K) atTop
      (𝓝 (isoPressure K - 3 * K)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    boundarySeries_tendsto_bound
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact mayerCoeff_partialSum_error K hK N hN

end Ising3D
