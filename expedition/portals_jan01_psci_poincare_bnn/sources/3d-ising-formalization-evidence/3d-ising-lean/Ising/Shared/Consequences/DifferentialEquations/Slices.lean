import Ising.Shared.Strips.Slices.StripRational
import Ising.Shared.Strips.Slices.StripDifference

/-!
# Rational slices: statement C2 of `Challenge_full.lean`
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-- `log Z_Λ^{HT}` is the `2`-expansion of the logarithm of the half-degree generating series of
the bonds of `Λ`. -/
theorem htLog_eq_expand_logSeries (Λ : Finset Site) :
    htLog Λ = MvPowerSeries.expand 2 two_ne_zero (logSeries (bonds Λ)) := by
  set Y : MvPowerSeries (Fin 3) ℚ := halfSeries (bonds Λ) - 1 with hY
  have hY₂ : ((MvPolynomial.map (Int.castRingHom ℚ) (htPolynomial Λ) :
      MvPolynomial (Fin 3) ℚ) : MvPowerSeries (Fin 3) ℚ) - 1 =
        MvPowerSeries.expand 2 two_ne_zero Y := by
    rw [hY, map_sub, map_one, halfSeries, MvPowerSeries.expand_eq_expand,
      ← MvPolynomial.map_expand, ← htPolynomial_eq_expand]
  have hc : MvPowerSeries.constantCoeff Y = 0 := by
    rw [← MvPowerSeries.constantCoeff_expand 2 two_ne_zero, ← hY₂, map_sub, map_one,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_map,
      constantCoeff_htPolynomial, map_one, sub_self]
  have hs : PowerSeries.HasSubst Y := PowerSeries.HasSubst.of_constantCoeff_zero hc
  have key : MvPowerSeries.expand 2 two_ne_zero ((PowerSeries.log ℚ).subst Y) =
      (PowerSeries.log ℚ).subst (MvPowerSeries.expand 2 two_ne_zero Y) :=
    MvPowerSeries.expand_subst 2 two_ne_zero (PowerSeries.hasSubst_iff.mp hs)
  rw [htLog, hY₂, ← key, logSeries]

/-- Parity: the coefficient of `x^{n 0} y^{n 1} z^{n 2}` in `log Z_Λ^{HT}` vanishes as soon as
one exponent is odd. -/
theorem coeff_htLog_eq_zero_of_odd (Λ : Finset Site) {n : Fin 3 →₀ ℕ} {i : Fin 3}
    (h : Odd (n i)) : MvPowerSeries.coeff n (htLog Λ) = 0 := by
  rw [htLog_eq_expand_logSeries]
  exact MvPowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _
    (fun hd ↦ Nat.not_even_iff_odd.mpr h (even_iff_two_dvd.mpr hd))

/-- The first coordinate of `expo a j k` is `a`. -/
theorem expo_apply_zero (a j k : ℕ) : expo a j k 0 = a := rfl

/-- **C2** (§0, "each `R_{j,k} ∈ ℚ(q)`"): every layer `R_{j,k}(q)` of
`f = Σ_{j,k} R_{j,k}(q) u^j v^k` is the expansion of a rational function of `q` with rational
coefficients. -/
theorem slice_htFreeEnergy_rational (j k : ℕ) :
    ∃ R : RatFunc ℚ, (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  have hH : IsRatSeries (∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2,
      PowerSeries.C ((-1 : ℚ) ^ (ε₀ + ε₁)) * slice ((PowerSeries.log ℚ).subst
        (stripRatio (2 * j + 1 - ε₀) (2 * k + 1 - ε₁) - 1)) (2 * j) (2 * k)) :=
    isRatSeries_sum _ _ fun _ _ ↦ isRatSeries_sum _ _ fun _ _ ↦
      isRatSeries_const_mul _ (isRatSeries_slice_log_stripRatio _ _ _ _)
  have hcoeff : (∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2,
      PowerSeries.C ((-1 : ℚ) ^ (ε₀ + ε₁)) * slice ((PowerSeries.log ℚ).subst
        (stripRatio (2 * j + 1 - ε₀) (2 * k + 1 - ε₁) - 1)) (2 * j) (2 * k)) =
      PowerSeries.mk fun n ↦
        if Even n then PowerSeries.coeff (n / 2) (slice htFreeEnergy j k) else 0 := by
    ext n
    simp only [map_sum, PowerSeries.coeff_C_mul, slice, PowerSeries.coeff_mk,
      coeff_log_stripRatio, expo_apply_zero]
    rcases Nat.even_or_odd' n with ⟨a, rfl | rfl⟩
    · have he : expo (2 * a) (2 * j) (2 * k) = 2 • expo a j k := by
        ext i
        fin_cases i <;> rfl
      simp only [even_two_mul, ite_true]
      rw [he, Nat.mul_div_cancel_left _ two_pos,
        coeff_htFreeEnergy_eq_strip a j k (2 * a) le_rfl]
    · have hz : ∀ Λ : Finset Site,
          MvPowerSeries.coeff (expo (2 * a + 1) (2 * j) (2 * k)) (htLog Λ) = 0 :=
        fun Λ ↦ coeff_htLog_eq_zero_of_odd Λ (i := 0) (odd_two_mul_add_one a)
      simp [hz]
  exact isRatSeries_exists_ratFunc (isRatSeries_of_comp_sq (hcoeff ▸ hH))

end Ising3D
