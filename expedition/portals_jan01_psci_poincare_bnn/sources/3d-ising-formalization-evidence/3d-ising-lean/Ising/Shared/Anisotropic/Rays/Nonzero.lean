import Ising.Shared.Anisotropic.Rays.SeriesCoeff
import Ising.Shared.Lattice.Coefficients.RectangleCoeff
import Ising.Shared.Lattice.Series.HexagonCoeff

/-!
# The ray series are nonzero
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The coefficient of `q_{d'} q_d²` (`d ≠ d'`) in `f` is `1` (summands in the other order). -/
theorem coeff_rect_swap_htFreeEnergy {d d' : Fin 3} (hdd' : d ≠ d') :
    MvPowerSeries.coeff (Finsupp.single d' 1 + Finsupp.single d 2) htFreeEnergy = 1 := by
  rw [add_comm]
  exact coeff_rect_htFreeEnergy hdd'

/-- The `q²`-coefficient of the ray series `F(q, c q)` is `c (c + 2)`. -/
theorem coeff_two_raySeries (c : ℂ) : PowerSeries.coeff 2 (raySeries c) = c * (c + 2) := by
  simp only [coeff_raySeries, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub,
    Nat.reduceAdd, coeff_equalTransverse, Finsupp.single_zero, add_zero, zero_add]
  rw [coeff_single_htFreeEnergy _ (by norm_num) (by norm_num),
    coeff_single_htFreeEnergy _ (by norm_num) (by norm_num),
    coeff_single_htFreeEnergy _ (by norm_num) (by norm_num),
    coeff_mixed_htFreeEnergy (by decide), coeff_mixed_htFreeEnergy (by decide),
    coeff_mixed_htFreeEnergy (by decide)]
  push_cast
  ring

/-- The `q³`-coefficient of the ray series `F(q, c q)` is `2 c + (2 + h) c² + 2 c³`, where
`h ≥ 4` is the coefficient of `q_x q_y q_z` in `f`. -/
theorem coeff_three_raySeries (c : ℂ) : ∃ h : ℚ, 4 ≤ h ∧
    PowerSeries.coeff 3 (raySeries c) = 2 * c + (2 + h) * c ^ 2 + 2 * c ^ 3 := by
  refine ⟨_, four_le_coeff_hex_htFreeEnergy, ?_⟩
  simp only [coeff_raySeries, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub,
    Nat.reduceAdd, coeff_equalTransverse, Finsupp.single_zero, add_zero, zero_add]
  rw [coeff_single_htFreeEnergy _ (by norm_num) (by norm_num),
    coeff_single_htFreeEnergy _ (by norm_num) (by norm_num),
    coeff_single_htFreeEnergy _ (by norm_num) (by norm_num),
    coeff_rect_htFreeEnergy (by decide), coeff_rect_htFreeEnergy (by decide),
    coeff_rect_htFreeEnergy (by decide), coeff_rect_swap_htFreeEnergy (by decide),
    coeff_rect_swap_htFreeEnergy (by decide), coeff_rect_swap_htFreeEnergy (by decide)]
  push_cast
  ring

/-- For `c ≠ 0` the ray series `F(q, c q)` is not zero: its `q²`-coefficient is `c² + 2c`, and
for `c = -2` its `q³`-coefficient is at least `4`. -/
theorem raySeries_ne_zero (c : ℂ) (hc : c ≠ 0) : raySeries c ≠ 0 := by
  intro h0
  have h2 := coeff_two_raySeries c
  rw [h0, map_zero] at h2
  have hc2 : c = -2 := by
    rcases mul_eq_zero.mp h2.symm with h | h
    · exact absurd h hc
    · exact eq_neg_of_add_eq_zero_left h
  obtain ⟨h, hh, h3⟩ := coeff_three_raySeries c
  rw [h0, map_zero, hc2] at h3
  have h3' : ((4 * h - 12 : ℚ) : ℂ) = 0 := by
    push_cast
    linear_combination -h3
  have : (4 * h - 12 : ℚ) = 0 := by exact_mod_cast h3'
  linarith

end Ising3D
