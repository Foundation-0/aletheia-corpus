import Ising.PaperII.ClosedForms.Onsager.Exclusion

/-!
# Stage NoGoH, part 6: a larger range of `α` from two further coefficients

With the coefficients `p_5 = 1980` and `p_6 = 24044` of the library
(`coeff_five_isotropicSeries`, `coeff_six_isotropicSeries`) the comparison of the coefficients
of `z⁹, …, z¹²` gives four further moments of any representation of the pressure series of the
cubic lattice in Onsager's shape (`noGoH_moments_ext`):

`M_9 = M_11 = 0`, `M_10 = 126α - 142899/512`, `M_12 = 462α - 2691585/2048`

(`j [z^j] ψ = 0, 19803, 0, 288531` for `j = 9, …, 12`, `noGoH_pressure_values_ext`). The
Hankel matrix `[[M_4, M_6, M_8], [M_6, M_8, M_10], [M_8, M_10, M_12]]` is positive
semidefinite (`noGoH_iso_form_ext`), so its determinant is nonnegative
(`noGoH_iso_det_nonneg`):

`7α³ - (436749/2048) α² + (109406187/524288) α - 92476107/16777216 ≥ 0`.

The cubic has the roots `0.0271…`, `0.9840…`, `29.4539…`. It equals
`7 (α - 17/16)(α - 147/5)(α - 193/71680) - (138423901/13107200) α - 2064961491/419430400`,
which is negative for `17/16 ≤ α ≤ 147/5`; and `M_4 < 0` for `α < 17/16`. Hence the pressure
series is not of Onsager's shape for any `α ≤ 147/5 = 29.4` (`noGoH_not_onsagerShape_ext`).

Only `p_1, …, p_6` enter; no coefficient beyond those of the library is used.
-/

set_option autoImplicit false

namespace Ising3D

/-- The numbers `j [z^j] ψ` for `j = 9, …, 12`: `0, 19803, 0, 288531`, from `p_5 = 1980` and
`p_6 = 24044`. -/
theorem noGoH_pressure_values_ext :
    (9 : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 9) onsager_isoPressureSeries = 0 ∧
    (10 : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 10) onsager_isoPressureSeries = 19803 ∧
    (11 : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 11) onsager_isoPressureSeries = 0 ∧
    (12 : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 12) onsager_isoPressureSeries =
      288531 := by
  have h9 := noGoH_coeff_pressure (j := 9) (by norm_num)
  have h10 := noGoH_coeff_pressure (j := 10) (by norm_num)
  have h11 := noGoH_coeff_pressure (j := 11) (by norm_num)
  have h12 := noGoH_coeff_pressure (j := 12) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Nat.cast_ofNat, h9]
    norm_num
  · rw [← Nat.cast_ofNat, h10]
    norm_num [coeff_five_isotropicSeries]
  · rw [← Nat.cast_ofNat, h11]
    norm_num
  · rw [← Nat.cast_ofNat, h12]
    norm_num [coeff_six_isotropicSeries]

/-- **Four further moments forced by the cubic lattice.** In the situation of `noGoH_moments`,
`M_9 = M_11 = 0`, `M_10 = 126α - 142899/512` and `M_12 = 462α - 2691585/2048`. The
coefficients of `z⁹, …, z¹²` are compared (`p_5`, `p_6` of the library); no hypothesis on the
weights or on the `a_i` is used. -/
theorem noGoH_moments_ext {m k : ℕ} {c : ℂ} {α : ℝ} {w : Fin k → ℝ}
    {a : Fin k → onsager_Angle m}
    (hF : onsager_isoPressureSeries =
      MvPowerSeries.C c + (α : ℂ) • (noGoH_logPlus - noGoH_logMinus) +
        ∑ i, ((w i : ℝ) : ℂ) •
          (onsager_torusMean (onsager_log (noGoH_sym (a i))) - (2 : ℂ) • noGoH_logPlus)) :
    noGoH_mom w a 9 = 0 ∧ noGoH_mom w a 10 = ((126 * α - 142899 / 512 : ℝ) : ℂ) ∧
    noGoH_mom w a 11 = 0 ∧ noGoH_mom w a 12 = ((462 * α - 2691585 / 2048 : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := noGoH_moments hF
  push_cast at h2 h4 h6 h8
  obtain ⟨p9, p10, p11, p12⟩ := noGoH_pressure_values_ext
  have s9 := noGoH_coeff_shape c α w a (j := 9) (by norm_num) (by norm_num)
  have s10 := noGoH_coeff_shape c α w a (j := 10) (by norm_num) (by norm_num)
  have s11 := noGoH_coeff_shape c α w a (j := 11) (by norm_num) (by norm_num)
  have s12 := noGoH_coeff_shape c α w a (j := 12) (by norm_num) (by norm_num)
  rw [← hF] at s9 s10 s11 s12
  norm_num [Finset.sum_range_succ, noGoH_tab] at s9 s10 s11 s12
  have h9 : noGoH_mom w a 9 = 0 := by
    linear_combination (1 / 512) * s9 - (1 / 512) * p9 - (81 / 256) * h1 + (207 / 32) * h3
      - (207 / 16) * h5 + (27 / 4) * h7
  have h10 : noGoH_mom w a 10 = 126 * (α : ℂ) - 142899 / 512 := by
    linear_combination (1 / 1024) * s10 - (1 / 1024) * p10 - (425 / 256) * h2 + (395 / 32) * h4
      - (275 / 16) * h6 + (15 / 2) * h8
  have h11 : noGoH_mom w a 11 = 0 := by
    linear_combination (1 / 2048) * s11 - (1 / 2048) * p11 + (121 / 1024) * h1
      - (1331 / 256) * h3 + (1331 / 64) * h5 - 22 * h7 + (33 / 4) * h9
  have h12 : noGoH_mom w a 12 = 462 * (α : ℂ) - 2691585 / 2048 := by
    linear_combination (1 / 4096) * s12 - (1 / 4096) * p12 + (219 / 256) * h2
      - (3177 / 256) * h4 + (129 / 4) * h6 - (219 / 8) * h8 + 9 * h10
  refine ⟨h9, ?_, h11, ?_⟩
  · push_cast
    exact h10
  · push_cast
    exact h12

/-- If the pressure series of the cubic lattice is of Onsager's shape with the parameter `α`,
then the quadratic form of the Hankel matrix
`[[M_4, M_6, M_8], [M_6, M_8, M_10], [M_8, M_10, M_12]]` of the forced moments is
nonnegative. -/
theorem noGoH_iso_form_ext {α : ℝ} (h : noGoH_OnsagerShape α onsager_isoPressureSeries)
    (x y z : ℝ) :
    0 ≤ x * x * (3 * α - 51 / 16) + y * y * (35 * α - 15651 / 256) +
      z * z * (462 * α - 2691585 / 2048) + 2 * (x * y) * (10 * α - 441 / 32) +
      2 * (x * z) * (35 * α - 15651 / 256) + 2 * (y * z) * (126 * α - 142899 / 512) := by
  obtain ⟨m, k, c, w, a, hw, ha, hF⟩ := h
  obtain ⟨-, -, -, h4, -, h6, -, h8⟩ := noGoH_moments hF
  obtain ⟨-, h10, -, h12⟩ := noGoH_moments_ext hF
  exact noGoH_form_three_real hw ha h4 h6 h8 h10 h12 x y z

/-- **A further necessary condition on `α`.** If the pressure series of the cubic lattice is of
Onsager's shape with the parameter `α`, then the determinant of the Hankel matrix of
`M_4, …, M_12` is nonnegative:
`7α³ - (436749/2048) α² + (109406187/524288) α - 92476107/16777216 ≥ 0`. -/
theorem noGoH_iso_det_nonneg {α : ℝ} (h : noGoH_OnsagerShape α onsager_isoPressureSeries) :
    0 ≤ 7 * α ^ 3 - 436749 / 2048 * α ^ 2 + 109406187 / 524288 * α -
      92476107 / 16777216 := by
  have h1 := noGoH_psd_three (noGoH_iso_form_ext h)
  have e : (3 * α - 51 / 16) * (35 * α - 15651 / 256) * (462 * α - 2691585 / 2048) +
      2 * (10 * α - 441 / 32) * (35 * α - 15651 / 256) * (126 * α - 142899 / 512) -
      (35 * α - 15651 / 256) ^ 3 - (3 * α - 51 / 16) * (126 * α - 142899 / 512) ^ 2 -
      (10 * α - 441 / 32) ^ 2 * (462 * α - 2691585 / 2048) =
      7 * α ^ 3 - 436749 / 2048 * α ^ 2 + 109406187 / 524288 * α -
        92476107 / 16777216 := by ring
  rw [← e]
  exact h1

/-- **The cubic lattice is not of Onsager's shape for `α ≤ 147/5`.** For every real
`α ≤ 147/5 = 29.4` the isotropic pressure series of the simple-cubic Ising model is not
`c + α log cosh 2K + Σ_i w_i ⟨log(1 - W a_i)⟩` with weights `w_i ≥ 0` and Laurent polynomials
`a_i` real on the torus, for any number of angles and of terms. The proof compares the
coefficients of `z¹, …, z¹²` (`p_1, …, p_6`). -/
theorem noGoH_not_onsagerShape_ext :
    ∀ α : ℝ, α ≤ 147 / 5 → ¬ noGoH_OnsagerShape α onsager_isoPressureSeries := by
  intro α hα h
  obtain ⟨h4, -⟩ := noGoH_iso_constraints h
  have hd := noGoH_iso_det_nonneg h
  have h17 : 0 ≤ α - 17 / 16 := by linarith
  have h29 : 0 ≤ 147 / 5 - α := by linarith
  have hs : 0 ≤ α - 193 / 71680 := by linarith
  have e : 7 * α ^ 3 - 436749 / 2048 * α ^ 2 + 109406187 / 524288 * α -
      92476107 / 16777216 =
      -(7 * ((α - 17 / 16) * (147 / 5 - α) * (α - 193 / 71680))) -
        138423901 / 13107200 * α - 2064961491 / 419430400 := by ring
  have h5 := mul_nonneg (mul_nonneg h17 h29) hs
  linarith

end Ising3D
