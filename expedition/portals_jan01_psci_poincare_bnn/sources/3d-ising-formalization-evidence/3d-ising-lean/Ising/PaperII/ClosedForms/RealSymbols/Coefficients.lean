import Ising.PaperII.ClosedForms.RealSymbols.Definitions

/-!
# Stage NoGoG, part 1: the coefficients of the torus mean of `log(1 - t a)`

For a Laurent polynomial `a` in `m` angles the linear symbol `noGoG_lin a = 1 - t a` has
`log(1 - t a) = -Σ_{n ≥ 1} tⁿ aⁿ / n`, so the torus mean has the coefficients

`[tⁿ] ⟨log(1 - t a)⟩ = -⟨aⁿ⟩ / n` for `n ≥ 1` (`noGoG_coeff_torusMean_log`),

where `⟨·⟩` is the constant term in the angles. No hypothesis on `a` is needed here.

Consequences recorded in this file:

* `noGoG_posLinType_onsagerType`: the class `noGoG_PosLinType` is contained in the library's
  class `OnsagerType` (the symbols are the `noGoG_lin (a i)`, the multipliers are `s w_i`);
* `noGoG_coeff_of_data`: for a series `F = c + s Σ_i w_i ⟨log(1 - t a_i)⟩` and `n ≥ 1`,
  `n [tⁿ] F = -s Σ_i w_i ⟨a_iⁿ⟩`.
-/

set_option autoImplicit false

namespace Ising3D

/-- The linear symbol `1 - t a` has the value `1` at `t = 0`. -/
theorem noGoG_constantCoeff_lin {m : ℕ} (a : onsager_Angle m) :
    MvPolynomial.constantCoeff (noGoG_lin a) = 1 := by
  simp [noGoG_lin]

/-- As a power series, `(1 - t a) - 1 = t · (-a)`. -/
theorem noGoG_coe_lin_sub_one {m : ℕ} (a : onsager_Angle m) :
    ((noGoG_lin a : MvPolynomial (Fin 1) (onsager_Angle m)) : onsager_Ser 1 m) - 1 =
      MvPowerSeries.X 0 * MvPowerSeries.C (-a) := by
  have h : noGoG_lin a = 1 + MvPolynomial.X 0 * MvPolynomial.C (-a) := by
    rw [noGoG_lin, map_neg]
    ring
  rw [h, MvPolynomial.coe_add, MvPolynomial.coe_one, MvPolynomial.coe_mul,
    MvPolynomial.coe_X, MvPolynomial.coe_C, add_sub_cancel_left]

/-- The coefficient of `tⁿ` in `(t · (-a))^k` is `(-a)^k` if `n = k` and `0` otherwise. -/
theorem noGoG_coeff_lin_pow {m : ℕ} (a : onsager_Angle m) (n k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 n)
      ((MvPowerSeries.X (0 : Fin 1) * MvPowerSeries.C (-a) : onsager_Ser 1 m) ^ k) =
      if n = k then (-a) ^ k else 0 := by
  rw [mul_pow, ← map_pow, MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_X_pow]
  by_cases h : n = k
  · subst h
    simp
  · have h2 : (Finsupp.single (0 : Fin 1) n) ≠ Finsupp.single 0 k := by
      intro h3
      exact h (Finsupp.single_injective 0 h3)
    simp [h, h2]

/-- **The coefficients of the torus mean of `log(1 - t a)`.** For every Laurent polynomial `a`
in the angles and every `n ≥ 1`, the coefficient of `tⁿ` is `-⟨aⁿ⟩ / n`, where `⟨aⁿ⟩` is the
constant term of `aⁿ`. -/
theorem noGoG_coeff_torusMean_log {m : ℕ} (a : onsager_Angle m) {n : ℕ} (hn : 1 ≤ n) :
    MvPowerSeries.coeff (Finsupp.single 0 n)
      (onsager_torusMean (onsager_log (noGoG_lin a))) = -(a ^ n).coeff 0 / n := by
  have hb : MvPowerSeries.constantCoeff
      ((noGoG_lin a : onsager_Ser 1 m) - 1) = 0 := by
    rw [map_sub, map_one, onsager_lg_constantCoeff_coe, noGoG_constantCoeff_lin, sub_self]
  have hq : (-a) ^ n = algebraMap ℚ (onsager_Angle m) ((-1) ^ n) * a ^ n := by
    rw [map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]
  rw [onsager_lg_coeff_torusMean, onsager_log, noGoB_log_subst_eq hb,
    cubAA_coeff_log_subst hb, noGoG_coe_lin_sub_one, Finsupp.degree_single]
  simp only [noGoG_coeff_lin_pow]
  rw [Finset.sum_eq_single n]
  · simp only [↓reduceIte]
    rw [hq, ← mul_assoc, ← map_mul, noGoC_coeff_algebraMap_mul]
    have h1 : ((-1 : ℚ) ^ (n + 1) / n * (-1) ^ n) = -1 / n := by
      rw [div_mul_eq_mul_div, ← pow_add]
      have h2 : n + 1 + n = 2 * n + 1 := by ring
      rw [h2, pow_succ, pow_mul]
      norm_num
    rw [h1]
    push_cast
    ring
  · intro k _ hk
    simp [Ne.symm hk]
  · intro h
    exact absurd (Finset.mem_Icc.2 ⟨hn, le_rfl⟩) h

/-- **The class is a subclass of the Onsager type.** A series `c + s Σ_i w_i ⟨log(1 - t a_i)⟩`
is of Onsager type in the sense of `OnsagerType`: the symbols are the linear polynomials
`1 - t a_i`, which equal `1` at `t = 0`, and the multipliers are the real numbers `s w_i`. -/
theorem noGoG_posLinType_onsagerType {F : MvPowerSeries (Fin 1) ℂ} (hF : noGoG_PosLinType F) :
    OnsagerType F := by
  obtain ⟨m, k, c, s, w, a, -, -, hF⟩ := hF
  exact ⟨m, k, c, fun i ↦ ((s * w i : ℝ) : ℂ), fun i ↦ noGoG_lin (a i),
    fun i ↦ noGoG_constantCoeff_lin (a i), hF⟩

/-- **Coefficients of a series of the class.** For `F = c + s Σ_i w_i ⟨log(1 - t a_i)⟩` and
`n ≥ 1`: `n [tⁿ] F = -s Σ_i w_i ⟨a_iⁿ⟩`. No hypothesis on the weights or on the `a_i`. -/
theorem noGoG_coeff_of_data {m k : ℕ} (c : ℂ) (s : ℝ) (w : Fin k → ℝ)
    (a : Fin k → onsager_Angle m) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 n) (MvPowerSeries.C c +
        ∑ i, ((s * w i : ℝ) : ℂ) • onsager_torusMean (onsager_log (noGoG_lin (a i)))) =
      -((s : ℂ) * ∑ i, (w i : ℂ) * ((a i) ^ n).coeff 0) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hne : (Finsupp.single (0 : Fin 1) n) ≠ 0 := by
    intro h
    rw [Finsupp.single_eq_zero] at h
    omega
  rw [map_add, MvPowerSeries.coeff_C]
  simp only [hne, ↓reduceIte]
  rw [zero_add, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MvPowerSeries.coeff_smul, noGoG_coeff_torusMean_log (a i) hn]
  push_cast
  field_simp

end Ising3D
