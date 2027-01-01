import Ising.Shared.Anisotropic.DifferentialEquations.ElemLayers
import Ising.Shared.Consequences.Arithmetic.Arithmetic

/-!
# The series `log(1 - q)` over `ℂ`

`PowerSeries.rescale (-1) (PowerSeries.log ℂ)` is the series `log(1 - q) = -Σ_{n ≥ 1} qⁿ / n`
(`PowerSeries.log` is `log(1 + X)`). Two facts are needed for statement C24 of
`Challenge_full.lean`:

* `adeElem_neg_log_not_isAlgebraic` — `-log(1 - q)` is not algebraic over `ℂ[q]` (its
  exponential `1 / (1 - q)` has integer coefficients, statement C10);
* `adeElem_derivative_log_mem` — its derivative `-1 / (1 - q)` is a rational series whose
  denominator is a power of `1 - q`.

See `ChallengeElemNoADE.lean`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- `-log(1 - q) = Σ_{n ≥ 1} qⁿ / n` is not algebraic over `ℂ[q]`. -/
theorem adeElem_neg_log_not_isAlgebraic :
    ¬ IsAlgebraic ℂ[X] (-(PowerSeries.rescale (-1 : ℂ) (PowerSeries.log ℂ))) := by
  set L : ℚ⟦X⟧ := (PowerSeries.log ℚ).subst (-(PowerSeries.X : ℚ⟦X⟧)) with hL
  have hX : MvPowerSeries.constantCoeff (-(PowerSeries.X : ℚ⟦X⟧)) = 0 := by
    rw [map_neg, neg_eq_zero]
    exact PowerSeries.constantCoeff_X
  have hL0 : MvPowerSeries.constantCoeff L = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero hX _ PowerSeries.constantCoeff_log
  have hnL0 : PowerSeries.constantCoeff (-L) = 0 := by
    rw [map_neg, neg_eq_zero]
    exact hL0
  have hinv : (1 - PowerSeries.X : ℚ⟦X⟧) * PowerSeries.mk 1 = 1 := by
    rw [mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one]
  have h1X : MvPowerSeries.constantCoeff (1 - PowerSeries.X : ℚ⟦X⟧) = 1 := by
    rw [map_sub, map_one, sub_eq_self]
    exact PowerSeries.constantCoeff_X
  have hM1 : MvPowerSeries.constantCoeff (PowerSeries.mk 1 : ℚ⟦X⟧) = 1 :=
    PowerSeries.coeff_mk 0 1
  have hnegL : -L = (PowerSeries.log ℚ).subst (PowerSeries.mk 1 - 1 : ℚ⟦X⟧) := by
    rw [log_subst_of_mul_eq_one (1 - PowerSeries.X) (PowerSeries.mk 1) h1X hinv,
      sub_sub_cancel_left]
  have hexpL : (PowerSeries.exp ℚ).subst (-L) = PowerSeries.mk 1 := by
    rw [hnegL]
    exact exp_log_subst_eq_self hM1
  have hM : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk 1) = PowerSeries.mk 1 := by
    ext n
    simp
  have hL' : L = PowerSeries.rescale (-1 : ℚ) (PowerSeries.log ℚ) := by
    rw [hL, ← neg_one_smul ℚ PowerSeries.X, ← PowerSeries.rescale_eq_subst]
  have hmap : PowerSeries.map (algebraMap ℚ ℂ) (-L) =
      -(PowerSeries.rescale (-1 : ℂ) (PowerSeries.log ℂ)) := by
    rw [map_neg, hL']
    congr 1
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      ← PowerSeries.map_log (algebraMap ℚ ℂ), PowerSeries.coeff_map, map_mul, map_pow, map_neg,
      map_one]
  intro halg
  rw [← hmap] at halg
  have hzero := eq_zero_of_isAlgebraic_of_exp_integral (-L) hnL0 (PowerSeries.mk 1)
    (PowerSeries.coeff_mk 0 1) (hexpL.trans hM.symm) halg
  have hL1 : PowerSeries.coeff 1 L = -1 := by
    rw [hL', PowerSeries.coeff_rescale]
    simp
  have h1 := congrArg (PowerSeries.coeff 1) hzero
  rw [map_neg, hL1] at h1
  simp at h1

/-- The derivative of `log(1 - q)` is `-1 / (1 - q) = -Σ qⁿ`. -/
theorem adeElem_derivative_log :
    PowerSeries.derivative (PowerSeries.rescale (-1 : ℂ) (PowerSeries.log ℂ)) =
      -(PowerSeries.mk 1) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_log,
    map_neg, PowerSeries.coeff_mk]
  have hn : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have hpow : (-1 : ℂ) ^ (n + 1) * (-1) ^ (n + 1 + 1) = -1 := by
    rw [pow_succ (-1 : ℂ) (n + 1), ← mul_assoc, ← mul_pow]
    simp
  simp only [Nat.add_one_ne_zero, ite_false, eq_ratCast, Pi.one_apply]
  push_cast
  field_simp
  linear_combination hpow

/-- The derivative of `log(1 - q)` is rational with denominator `1 - q`. -/
theorem adeElem_derivative_log_mem :
    PowerSeries.derivative (PowerSeries.rescale (-1 : ℂ) (PowerSeries.log ℂ)) ∈
      fracSeries (Submonoid.powers (1 - Polynomial.X : ℂ[X])) := by
  refine ⟨-1, 1 - Polynomial.X, Submonoid.mem_powers _, ?_⟩
  rw [adeElem_derivative_log, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X,
    Polynomial.coe_neg, Polynomial.coe_one, mul_neg, mul_comm,
    PowerSeries.mk_one_mul_one_sub_eq_one]

end Ising3D
