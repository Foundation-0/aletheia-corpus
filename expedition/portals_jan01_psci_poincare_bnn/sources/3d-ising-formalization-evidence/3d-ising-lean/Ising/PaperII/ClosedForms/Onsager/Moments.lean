import Ising.PaperII.ClosedForms.Onsager.Coefficients

/-!
# Stage NoGoH, part 3: the moments forced by the cubic lattice

The isotropic pressure series of the simple-cubic Ising model in `z = tanh K` is
`ψ = ln 2 - (3/2) log(1 - z²) + p(z²)` (`onsager_isoPressureSeries`,
`noGoF_isoPressure_eq_toFin`), with `p = 3t² + 22t³ + (375/2)t⁴ + ⋯` (`isotropicSeries`). Hence
(`noGoH_coeff_pressure`) `j [z^j] ψ = 3 + j p_{j/2}` for even `j ≥ 2` and `0` for odd `j`:

`j [z^j] ψ = 0, 3, 0, 15, 0, 135, 0, 1503` for `j = 1, …, 8` (`noGoH_pressure_values`),

from `p_1 = 0`, `p_2 = 3`, `p_3 = 22`, `p_4 = 375/2` only.

If `ψ` is of Onsager's shape with the parameter `α` and the data `(w, a)`, the comparison with
`noGoH_coeff_shape` is a triangular linear system for the moments
`M_n = Σ_i w_i ⟨a_iⁿ⟩`, with the solution (`noGoH_moments`)

`M_1 = M_3 = M_5 = M_7 = 0`, `M_2 = α - 3/4`, `M_4 = 3α - 51/16`, `M_6 = 10α - 441/32`,
`M_8 = 35α - 15651/256`.

The eight equations are `0 = -2 M_1`, `3 = 4α - 4 M_2`, `0 = 18 M_1 - 8 M_3`,
`15 = 48 M_2 - 16 M_4`, `0 = -50 M_1 + 120 M_3 - 32 M_5`,
`135 = 4α - 228 M_2 + 288 M_4 - 64 M_6`, `0 = 98 M_1 - 784 M_3 + 672 M_5 - 128 M_7`,
`1503 = 704 M_2 - 2368 M_4 + 1536 M_6 - 256 M_8`. No hypothesis on the weights or on the
`a_i` is used: the moments of ANY representation of this shape are determined.
-/

set_option autoImplicit false

namespace Ising3D

/-- **The coefficients of the pressure series of the cubic lattice** in `z = tanh K`: for
`j ≥ 1`, `j [z^j] ψ = 3 + j p_{j/2}` if `j` is even and `0` if `j` is odd, where
`ψ = ln 2 - (3/2) log(1 - z²) + p(z²)`. -/
theorem noGoH_coeff_pressure {j : ℕ} (hj : 1 ≤ j) :
    (j : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 j) onsager_isoPressureSeries =
      if 2 ∣ j then 3 + (j : ℂ) * ((PowerSeries.coeff (j / 2) isotropicSeries : ℚ) : ℂ)
      else 0 := by
  have hne : (Finsupp.single (0 : Fin 1) j) ≠ 0 := by
    intro h
    rw [Finsupp.single_eq_zero] at h
    omega
  have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [noGoF_isoPressure_eq_toFin, map_add, MvPowerSeries.coeff_C,
    ite_eq_right_of_eq_false _ _ (eq_false hne), zero_add, noGoC_coeff_toFin,
    Finsupp.single_eq_same, artMerPQ, artMerFQ, map_add, PowerSeries.coeff_mk,
    PowerSeries.coeff_expand]
  by_cases h : 2 ∣ j
  · have he : j ≠ 0 ∧ Even j := ⟨by omega, (even_iff_two_dvd).2 h⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_left_of_eq_true _ _ (eq_true he)]
    push_cast
    field_simp
  · have he : ¬ (j ≠ 0 ∧ Even j) := fun h2 ↦ h ((even_iff_two_dvd).1 h2.2)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false he)]
    push_cast
    ring

/-- The numbers `j [z^j] ψ` for `j = 1, …, 8`: `0, 3, 0, 15, 0, 135, 0, 1503`, from
`p_1 = 0`, `p_2 = 3`, `p_3 = 22`, `p_4 = 375/2`. -/
theorem noGoH_pressure_values :
    (1 : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 1) onsager_isoPressureSeries = 0 ∧
    (2 : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 2) onsager_isoPressureSeries = 3 ∧
    (3 : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 3) onsager_isoPressureSeries = 0 ∧
    (4 : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 4) onsager_isoPressureSeries = 15 ∧
    (5 : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 5) onsager_isoPressureSeries = 0 ∧
    (6 : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 6) onsager_isoPressureSeries = 135 ∧
    (7 : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 7) onsager_isoPressureSeries = 0 ∧
    (8 : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 8) onsager_isoPressureSeries = 1503 := by
  have h1 := noGoH_coeff_pressure (j := 1) (by norm_num)
  have h2 := noGoH_coeff_pressure (j := 2) (by norm_num)
  have h3 := noGoH_coeff_pressure (j := 3) (by norm_num)
  have h4 := noGoH_coeff_pressure (j := 4) (by norm_num)
  have h5 := noGoH_coeff_pressure (j := 5) (by norm_num)
  have h6 := noGoH_coeff_pressure (j := 6) (by norm_num)
  have h7 := noGoH_coeff_pressure (j := 7) (by norm_num)
  have h8 := noGoH_coeff_pressure (j := 8) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.cast_one, h1]
    norm_num
  · rw [← Nat.cast_ofNat, h2]
    norm_num [coeff_one_isotropicSeries]
  · rw [← Nat.cast_ofNat, h3]
    norm_num
  · rw [← Nat.cast_ofNat, h4]
    norm_num [coeff_two_isotropicSeries]
  · rw [← Nat.cast_ofNat, h5]
    norm_num
  · rw [← Nat.cast_ofNat, h6]
    norm_num [coeff_three_isotropicSeries]
  · rw [← Nat.cast_ofNat, h7]
    norm_num
  · rw [← Nat.cast_ofNat, h8]
    norm_num [coeff_four_isotropicSeries]

/-- **The moments forced by the cubic lattice.** If the isotropic pressure series of the
simple-cubic Ising model is `c + α log cosh 2K + Σ_i w_i ⟨log(1 - W a_i)⟩` (Onsager's shape,
written as in `noGoH_OnsagerShape`), then the moments `M_n = Σ_i w_i ⟨a_iⁿ⟩` are

`M_1 = M_3 = M_5 = M_7 = 0`, `M_2 = α - 3/4`, `M_4 = 3α - 51/16`, `M_6 = 10α - 441/32`,
`M_8 = 35α - 15651/256`.

Only the coefficients of `z¹, …, z⁸` are compared (`p_1, …, p_4` of the library); no hypothesis
on the weights `w_i` or on the Laurent polynomials `a_i` is used. -/
theorem noGoH_moments {m k : ℕ} {c : ℂ} {α : ℝ} {w : Fin k → ℝ} {a : Fin k → onsager_Angle m}
    (hF : onsager_isoPressureSeries =
      MvPowerSeries.C c + (α : ℂ) • (noGoH_logPlus - noGoH_logMinus) +
        ∑ i, ((w i : ℝ) : ℂ) •
          (onsager_torusMean (onsager_log (noGoH_sym (a i))) - (2 : ℂ) • noGoH_logPlus)) :
    noGoH_mom w a 1 = 0 ∧ noGoH_mom w a 2 = ((α - 3 / 4 : ℝ) : ℂ) ∧
    noGoH_mom w a 3 = 0 ∧ noGoH_mom w a 4 = ((3 * α - 51 / 16 : ℝ) : ℂ) ∧
    noGoH_mom w a 5 = 0 ∧ noGoH_mom w a 6 = ((10 * α - 441 / 32 : ℝ) : ℂ) ∧
    noGoH_mom w a 7 = 0 ∧ noGoH_mom w a 8 = ((35 * α - 15651 / 256 : ℝ) : ℂ) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := noGoH_pressure_values
  have s1 := noGoH_coeff_shape c α w a (j := 1) (by norm_num) (by norm_num)
  have s2 := noGoH_coeff_shape c α w a (j := 2) (by norm_num) (by norm_num)
  have s3 := noGoH_coeff_shape c α w a (j := 3) (by norm_num) (by norm_num)
  have s4 := noGoH_coeff_shape c α w a (j := 4) (by norm_num) (by norm_num)
  have s5 := noGoH_coeff_shape c α w a (j := 5) (by norm_num) (by norm_num)
  have s6 := noGoH_coeff_shape c α w a (j := 6) (by norm_num) (by norm_num)
  have s7 := noGoH_coeff_shape c α w a (j := 7) (by norm_num) (by norm_num)
  have s8 := noGoH_coeff_shape c α w a (j := 8) (by norm_num) (by norm_num)
  rw [← hF] at s1 s2 s3 s4 s5 s6 s7 s8
  norm_num [Finset.sum_range_succ, noGoH_tab] at s1 s2 s3 s4 s5 s6 s7 s8
  have h1 : noGoH_mom w a 1 = 0 := by
    linear_combination (1 / 2) * s1 - (1 / 2) * p1
  have h2 : noGoH_mom w a 2 = (α : ℂ) - 3 / 4 := by
    linear_combination (1 / 4) * s2 - (1 / 4) * p2
  have h3 : noGoH_mom w a 3 = 0 := by
    linear_combination (1 / 8) * s3 - (1 / 8) * p3 + (9 / 4) * h1
  have h4 : noGoH_mom w a 4 = 3 * (α : ℂ) - 51 / 16 := by
    linear_combination (1 / 16) * s4 - (1 / 16) * p4 + 3 * h2
  have h5 : noGoH_mom w a 5 = 0 := by
    linear_combination (1 / 32) * s5 - (1 / 32) * p5 - (25 / 16) * h1 + (15 / 4) * h3
  have h6 : noGoH_mom w a 6 = 10 * (α : ℂ) - 441 / 32 := by
    linear_combination (1 / 64) * s6 - (1 / 64) * p6 - (57 / 16) * h2 + (9 / 2) * h4
  have h7 : noGoH_mom w a 7 = 0 := by
    linear_combination (1 / 128) * s7 - (1 / 128) * p7 + (49 / 64) * h1 - (49 / 8) * h3 +
      (21 / 4) * h5
  have h8 : noGoH_mom w a 8 = 35 * (α : ℂ) - 15651 / 256 := by
    linear_combination (1 / 256) * s8 - (1 / 256) * p8 + (11 / 4) * h2 - (37 / 4) * h4 + 6 * h6
  refine ⟨h1, ?_, h3, ?_, h5, ?_, h7, ?_⟩
  · push_cast
    exact h2
  · push_cast
    exact h4
  · push_cast
    exact h6
  · push_cast
    exact h8

end Ising3D
