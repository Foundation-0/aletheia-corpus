import Ising.Shared.Lattice.Series.IsoHTIdentity
import Ising.Shared.Analysis.PowerSeries.LogIsoPolySeries
import Ising.Shared.Lattice.Series.TendstoIsoCoeff
import Ising.Shared.Foundations.BondsDensity

/-!
# The physical pressure is the sum of the high-temperature series near `K = 0`
-/

open Filter Topology

namespace Ising3D

/-- **C5, isotropic case.** For `tanh² K < 1/100` the physical pressure is
`ln 2 + 3 ln cosh K + p(tanh² K)`, the thermodynamic limit exists, and `p` is the sum of the
isotropic high-temperature series. -/
theorem isoPressure_eq_series (K : ℝ) (ht : Real.tanh K ^ 2 < 1 / 100) :
    isoPressure K = Real.log 2 + 3 * Real.log (Real.cosh K) +
      ∑' n : ℕ, ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * (Real.tanh K ^ 2) ^ n := by
  have ht0 : 0 ≤ Real.tanh K ^ 2 := sq_nonneg _
  have hcosh : 0 < Real.cosh K := Real.cosh_pos K
  have hlog : ∀ L : Fin 3 → ℕ, Real.log (partitionFn (box L) (fun _ ↦ K) 0) =
      ((L 0 * L 1 * L 2 : ℕ) : ℝ) * Real.log 2 +
        ((bonds (box L)).card : ℝ) * Real.log (Real.cosh K) +
        ∑' n : ℕ, ((PowerSeries.coeff n (MvPowerSeries.rename (fun _ : Fin 3 ↦ ())
          (logSeries (bonds (box L))) : PowerSeries ℚ) : ℚ) : ℝ) * (Real.tanh K ^ 2) ^ n := by
    intro L
    have hP := eval₂_isoPoly_pos (bonds (box L)) _ ht0
    rw [partitionFn_iso_eq, Real.log_mul (by positivity) hP.ne', Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_pow, card_box,
      (hasSum_log_isoPoly _ _ ht0 ht).tsum_eq]
  have hdom : ∀ (L : Fin 3 → ℕ) (n : ℕ),
      ‖((PowerSeries.coeff n (MvPowerSeries.rename (fun _ : Fin 3 ↦ ())
          (logSeries (bonds (box L))) : PowerSeries ℚ) : ℚ) : ℝ) /
          ((L 0 * L 1 * L 2 : ℕ) : ℝ) * (Real.tanh K ^ 2) ^ n‖ ≤
        3 * (100 * Real.tanh K ^ 2) ^ n := by
    intro L n
    have hc := abs_coeff_rename_logSeries_le (bonds (box L)) n
    have hb : ((bonds (box L)).card : ℝ) ≤ 3 * ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by
      exact_mod_cast card_bonds_box_le_three_mul L
    rw [norm_mul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      Nat.abs_cast, abs_of_nonneg (pow_nonneg ht0 _), mul_pow,
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht0 _)
    rcases (Nat.cast_nonneg (α := ℝ) (L 0 * L 1 * L 2)).eq_or_lt with hN | hN
    · rw [← hN, div_zero]
      positivity
    · rw [div_le_iff₀ hN]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 100) n]
  have hsum : Summable fun n : ℕ ↦ 3 * (100 * Real.tanh K ^ 2) ^ n :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left 3
  have h2 := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) hsum
    (fun n ↦ (tendsto_coeff_rename_logSeries_box n).mul_const ((Real.tanh K ^ 2) ^ n))
    (Eventually.of_forall hdom)
  have h1 := (tendsto_card_bonds_box_div.mul_const (Real.log (Real.cosh K)))
  have hT := ((tendsto_const_nhds (x := Real.log 2)).add h1).add h2
  unfold isoPressure pressure
  refine (hT.congr' ?_).limUnder_eq
  filter_upwards [eventually_ge_atTop (fun _ : Fin 3 ↦ 1)] with L hL
  have hN : (0 : ℝ) < ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by
    have h0 := hL 0
    have h1 := hL 1
    have h2 := hL 2
    simp only at h0 h1 h2
    exact_mod_cast Nat.mul_pos (Nat.mul_pos h0 h1) h2
  rw [hlog, add_div, add_div, mul_div_cancel_left₀ _ hN.ne', ← tsum_div_const]
  congr 1
  · ring
  · congr 1
    ext n
    ring

end Ising3D
