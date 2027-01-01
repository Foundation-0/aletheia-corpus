import Ising.PaperII.ClosedForms.Onsager.Log

/-!
# Stage NoGoH: Onsager's shape is a subclass of the Onsager type

A series of Onsager's shape (`noGoH_OnsagerShape α F`) is

`F = c + α (log(1 + z²) - log(1 - z²)) + Σ_i w_i (⟨log P_i⟩ - 2 log(1 + z²))`,
`P_i = noGoH_sym (a i)`,

that is `F = c + Σ_i w_i ⟨log P_i⟩ + (α - 2 Σ_i w_i) log(1 + z²) - α log(1 - z²)`. Each symbol
`P_i` is a polynomial in `z` with Laurent-polynomial coefficients and `P_i(0) = 1`
(`noGoH_constantCoeff_sym`), and `log(1 ± z²)` are logarithms of polynomials in the coupling
alone, which the class `OnsagerType` absorbs (`onsager_type_add_log`). Hence `F` is of Onsager
type in the sense of `OnsagerDefs` (`noGoH_onsagerShape_onsagerType`). No hypothesis on the
weights or on the `a_i` is needed for this inclusion.
-/

set_option autoImplicit false

namespace Ising3D

/-- **Onsager's shape is of Onsager type.** A series
`c + α log cosh 2K + Σ_i w_i (⟨log((1 + z²)² - 2z(1 - z²) a_i)⟩ - 2 log(1 + z²))` is of Onsager
type in the sense of `OnsagerType`: the symbols are `noGoH_sym (a i)`, `1 + z²` and `1 - z²`,
with the multipliers `w_i`, `α - 2 Σ_i w_i` and `-α`. -/
theorem noGoH_onsagerShape_onsagerType {α : ℝ} {F : MvPowerSeries (Fin 1) ℂ}
    (h : noGoH_OnsagerShape α F) : OnsagerType F := by
  obtain ⟨m, k, c, w, a, -, -, rfl⟩ := h
  have base : OnsagerType (MvPowerSeries.C c +
      ∑ i, ((w i : ℝ) : ℂ) • onsager_torusMean (onsager_log (noGoH_sym (a i)))) :=
    ⟨m, k, c, fun i ↦ ((w i : ℝ) : ℂ), fun i ↦ noGoH_sym (a i),
      fun i ↦ noGoH_constantCoeff_sym (a i), rfl⟩
  have h1 := onsager_type_add_log base (1 + MvPolynomial.X 0 ^ 2) (by simp)
    ((α : ℂ) - 2 * ∑ i, (w i : ℂ))
  have h2 := onsager_type_add_log h1 (1 + MvPolynomial.C (-1) * MvPolynomial.X 0 ^ 2)
    (by simp) (-(α : ℂ))
  have e1 : ((1 + MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℂ) : MvPowerSeries (Fin 1) ℂ) - 1 =
      MvPowerSeries.X 0 ^ 2 := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_one, MvPolynomial.coe_pow, MvPolynomial.coe_X,
      add_sub_cancel_left]
  have e2 : ((1 + MvPolynomial.C (-1) * MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℂ) :
      MvPowerSeries (Fin 1) ℂ) - 1 = -(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2 := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_one, MvPolynomial.coe_mul, MvPolynomial.coe_C,
      MvPolynomial.coe_pow, MvPolynomial.coe_X, add_sub_cancel_left, map_neg, map_one,
      neg_one_mul]
  rw [e1, e2] at h2
  have e3 : ∑ i, ((w i : ℝ) : ℂ) •
      (onsager_torusMean (onsager_log (noGoH_sym (a i))) - (2 : ℂ) • noGoH_logPlus) =
      ∑ i, ((w i : ℝ) : ℂ) • onsager_torusMean (onsager_log (noGoH_sym (a i))) -
        (2 * ∑ i, (w i : ℂ)) • noGoH_logPlus := by
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
    rw [← Finset.sum_smul, Finset.mul_sum]
    simp only [mul_comm]
  rw [e3]
  convert h2 using 1
  rw [noGoH_logPlus, noGoH_logMinus]
  module

end Ising3D
