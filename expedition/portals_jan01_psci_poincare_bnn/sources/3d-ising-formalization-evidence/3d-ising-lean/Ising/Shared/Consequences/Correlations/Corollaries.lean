import Ising.Shared.Analysis.Convergence.RadiusReduction
import Ising.Shared.Isotropic.Coupling.KSeriesValues

/-!
# Further statements of `Challenge_full.lean` that follow from the library: C4, C5 (isotropic
case) and C20
-/

namespace Ising3D

/-- **C4** (convergence of `p`): the isotropic series converges on `|t| ≤ 1/144`. -/
theorem isotropicSeries_summable (t : ℂ) (ht : ‖t‖ ≤ 1 / 144) :
    Summable fun n : ℕ ↦ ((PowerSeries.coeff n isotropicSeries : ℚ) : ℂ) * t ^ n := by
  have hs := (summable_coeff_isotropicSeries_mul_pow (norm_nonneg t) (by linarith)).abs
  refine Summable.of_norm_bounded hs fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_ratCast, abs_mul,
    abs_of_nonneg (pow_nonneg (norm_nonneg t) n)]

set_option linter.unusedVariables false in
/-- **C5** (isotropic case, in the form of the handoff): for `K ≥ 0` with `tanh² K ≤ 1/144`,
`ψ(K) = ln 2 - (3/2) ln(1 - t) + p(t)` with `t = tanh² K`. (The sign condition on `K` is not
needed.) -/
theorem isoPressure_eq_elementary_add_series (K : ℝ) (hK : 0 ≤ K)
    (ht : Real.tanh K ^ 2 ≤ 1 / 144) :
    isoPressure K = Real.log 2 - 3 / 2 * Real.log (1 - Real.tanh K ^ 2) +
      ∑' n : ℕ, ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * (Real.tanh K ^ 2) ^ n := by
  rw [isoPressure_eq_series K (by linarith)]
  linarith [neg_log_one_sub_tanh_sq K]

/-- **C20** (Lemma L1): `p` is not entire in `t`: its power series does not converge on all of
`ℂ`. -/
theorem isotropicSeries_not_entire :
    ¬ ∀ z : ℂ, Summable fun n : ℕ ↦ ((PowerSeries.coeff n isotropicSeries : ℚ) : ℂ) * z ^ n := by
  intro h
  obtain ⟨C, hC⟩ := (h 2).tendsto_atTop_zero.norm.bddAbove_range
  have h2 : ((2 : NNReal) : ENNReal) ≤ (cSeries isotropicSeries).radius := by
    refine (cSeries isotropicSeries).le_radius_of_bound C fun n ↦ ?_
    have hn : ‖((PowerSeries.coeff n isotropicSeries : ℚ) : ℂ) * 2 ^ n‖ ≤ C := hC ⟨n, rfl⟩
    rw [norm_mul, norm_pow, Complex.norm_ratCast] at hn
    rw [cSeries, FormalMultilinearSeries.ofScalars_norm, Complex.norm_ratCast]
    simpa using hn
  have h21 := h2.trans radius_isotropicSeries_le_one
  norm_num at h21

end Ising3D
