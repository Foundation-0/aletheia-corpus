import Ising.PaperII.ClosedForms.RealSymbols.Coefficients
import Ising.PaperII.ClosedForms.RealSymbols.Hankel

/-!
# Stage NoGoG, part 3: the positivity criterion and the isotropic series

Let `F = c + s Σ_l w_l ⟨log(1 - t a_l)⟩` with `s` real, `w_l ≥ 0` and `a_l` self-adjoint
(`noGoG_PosLinType F`). By `noGoG_coeff_of_data`, `ν_k := (k+2) [t^{k+2}] F = -s Σ_l w_l
⟨a_l^{k+2}⟩`, and by `noGoG_hankel_nonneg` each Hankel form `Σ_{i,j} ξ_i ξ_j ⟨a_l^{i+j+2}⟩` is a
nonnegative real number. Hence (`noGoG_criterion`) there is ONE real number `σ = -s` such that
for every `K` and every real `ξ_0, …, ξ_K`

`Σ_{i,j ≤ K} ξ_i ξ_j ν_{i+j} = σ · r` with a real `r ≥ 0`:

the Hankel form of `ν` is real and has one sign. (A formulation "`s` times the form is `≤ 0`"
alone would be empty for `s = 0`; the statement proved here fixes the sign `σ` before `K` and
`ξ` and is what the exclusion uses.)

For the isotropic series `p = 3t² + 22t³ + (375/2)t⁴ + 1980t⁵ + 24044t⁶ + ⋯` of the
simple-cubic Ising model (five coefficients, `coeff_two_isotropicSeries`, …,
`coeff_six_isotropicSeries`) the sequence starts `ν = (6, 66, 750, 9900, 144264)`. The form
takes the value `6 > 0` at `ξ = (1)` and the value `-1006776 < 0` at `ξ = (2525, -275, 4)`
(`noGoG_iso_form_pos`, `noGoG_iso_form_neg`), so `p` is not of the class
(`noGoG_iso_not_posLinType`).

The same holds for `p` as a series in `z = tanh K`, `p(z²) = onsager_sq (noGoC_toFin p)`
(`noGoG_isoSq_not_posLinType`): in the variable `z` the odd-indexed part of the sequence `ν` is
twice the sequence above, so the vectors `ξ = (0, 1)` and `ξ = (0, 2525, 0, -275, 0, 4)` give
the values `12` and `-2013552`. Only the same five coefficients are used.
-/

set_option autoImplicit false

namespace Ising3D

/-- **The positivity criterion.** If `F` is a constant plus a real multiple of a combination
with nonnegative weights of torus means of `log(1 - t a_l)`, `a_l` self-adjoint, in any number
of angles, then the Hankel form of the sequence `ν_k = (k+2) [t^{k+2}] F` is real and has one
sign: there is a real `σ`, the same for all `K` and all real vectors `ξ`, such that
`Σ_{i,j ≤ K} ξ_i ξ_j (i+j+2) [t^{i+j+2}] F = σ r` with a real number `r ≥ 0`. -/
theorem noGoG_criterion {F : MvPowerSeries (Fin 1) ℂ} (hF : noGoG_PosLinType F) :
    ∃ σ : ℝ, ∀ (K : ℕ) (ξ : ℕ → ℝ), ∃ r : ℝ, 0 ≤ r ∧
      ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
        ((ξ i * ξ j : ℝ) : ℂ) * (((i + j + 2 : ℕ) : ℂ) *
          MvPowerSeries.coeff (Finsupp.single 0 (i + j + 2)) F) = ((σ * r : ℝ) : ℂ) := by
  obtain ⟨m, k, c, s, w, a, hw, ha, rfl⟩ := hF
  refine ⟨-s, fun K ξ ↦ ?_⟩
  choose r hr0 hr using fun l : Fin k ↦ noGoG_hankel_nonneg (ha l) K ξ
  refine ⟨∑ l, w l * r l, Finset.sum_nonneg fun l _ ↦ mul_nonneg (hw l) (hr0 l), ?_⟩
  have key : ∀ i j : ℕ, ((ξ i * ξ j : ℝ) : ℂ) * (((i + j + 2 : ℕ) : ℂ) *
      MvPowerSeries.coeff (Finsupp.single 0 (i + j + 2)) (MvPowerSeries.C c +
        ∑ l, ((s * w l : ℝ) : ℂ) • onsager_torusMean (onsager_log (noGoG_lin (a l))))) =
      ∑ l, (-((s : ℂ) * (w l : ℂ))) *
        (((ξ i * ξ j : ℝ) : ℂ) * ((a l) ^ (i + j + 2)).coeff 0) := by
    intro i j
    rw [noGoG_coeff_of_data c s w a (by omega : 1 ≤ i + j + 2), mul_neg, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  simp only [key]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
  simp only [← Finset.mul_sum, hr]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- The Hankel form of a rational series `G`, viewed as a complex series in the coupling of
`Fin 1`, is the cast of the same form computed in the real numbers. -/
theorem noGoG_form_toFin (G : PowerSeries ℚ) (K : ℕ) (ξ : ℕ → ℝ) :
    ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
        ((ξ i * ξ j : ℝ) : ℂ) * (((i + j + 2 : ℕ) : ℂ) *
          MvPowerSeries.coeff (Finsupp.single 0 (i + j + 2)) (noGoC_toFin G)) =
      ((∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
        ξ i * ξ j * (((i + j + 2 : ℕ) : ℝ) *
          ((PowerSeries.coeff (i + j + 2) G : ℚ) : ℝ)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [noGoC_coeff_toFin, Finsupp.single_eq_same]
  push_cast
  ring

/-- For the isotropic series the form at `K = 0`, `ξ = (1)` is `2 p_2 = 6`. -/
theorem noGoG_iso_form_pos :
    ∑ i ∈ Finset.range (0 + 1), ∑ j ∈ Finset.range (0 + 1),
        (fun _ : ℕ ↦ (1 : ℝ)) i * (fun _ : ℕ ↦ (1 : ℝ)) j * (((i + j + 2 : ℕ) : ℝ) *
          ((PowerSeries.coeff (i + j + 2) isotropicSeries : ℚ) : ℝ)) = 6 := by
  simp [coeff_two_isotropicSeries]
  norm_num

/-- For the isotropic series the form at `K = 2`, `ξ = (2525, -275, 4)` is `-1006776`: the
matrix of the form is `[[6, 66, 750], [66, 750, 9900], [750, 9900, 144264]]`, built from
`p_2 = 3`, `p_3 = 22`, `p_4 = 375/2`, `p_5 = 1980`, `p_6 = 24044`. -/
theorem noGoG_iso_form_neg :
    ∑ i ∈ Finset.range (2 + 1), ∑ j ∈ Finset.range (2 + 1),
        (fun i : ℕ ↦ if i = 0 then (2525 : ℝ) else if i = 1 then -275 else 4) i *
          (fun i : ℕ ↦ if i = 0 then (2525 : ℝ) else if i = 1 then -275 else 4) j *
          (((i + j + 2 : ℕ) : ℝ) *
          ((PowerSeries.coeff (i + j + 2) isotropicSeries : ℚ) : ℝ)) = -1006776 := by
  simp [Finset.sum_range_succ, coeff_two_isotropicSeries,
    coeff_three_isotropicSeries, coeff_four_isotropicSeries, coeff_five_isotropicSeries,
    coeff_six_isotropicSeries]
  norm_num

/-- A real number `σ` cannot satisfy `σ r₁ = x > 0` and `σ r₂ = y < 0` with `r₁, r₂ ≥ 0`. -/
theorem noGoG_sign_contra {σ r₁ r₂ x y : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hx : 0 < x)
    (hy : y < 0) (h₁ : x = σ * r₁) (h₂ : y = σ * r₂) : False := by
  have hpos : 0 < σ := by
    by_contra hneg
    have h3 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hr₁
    linarith
  have h3 := mul_nonneg hpos.le hr₂
  linarith

/-- **The isotropic series is not of the class.** The high-temperature series `p(t)`,
`t = tanh² K`, of the zero-field pressure of the simple-cubic Ising model is not a constant
plus a real multiple of a combination with nonnegative weights of torus means of
`log(1 - t a_i)` with `a_i` real on the torus, for any number of angles and of terms. The proof
uses the coefficients `p_2, …, p_6` only. -/
theorem noGoG_iso_not_posLinType : ¬ noGoG_PosLinType (noGoC_toFin isotropicSeries) := by
  intro h
  obtain ⟨σ, hσ⟩ := noGoG_criterion h
  obtain ⟨r1, hr1, e1⟩ := hσ 0 (fun _ ↦ 1)
  obtain ⟨r2, hr2, e2⟩ := hσ 2 (fun i ↦ if i = 0 then 2525 else if i = 1 then -275 else 4)
  rw [noGoG_form_toFin, noGoG_iso_form_pos] at e1
  rw [noGoG_form_toFin, noGoG_iso_form_neg] at e2
  exact noGoG_sign_contra hr1 hr2 (by norm_num) (by norm_num)
    (Complex.ofReal_injective e1) (Complex.ofReal_injective e2)

/-- For `p(z²)` the form at `K = 1`, `ξ = (0, 1)` is `4 p_2 = 12`. -/
theorem noGoG_isoSq_form_pos :
    ∑ i ∈ Finset.range (1 + 1), ∑ j ∈ Finset.range (1 + 1),
        (fun i : ℕ ↦ if i = 1 then (1 : ℝ) else 0) i *
          (fun i : ℕ ↦ if i = 1 then (1 : ℝ) else 0) j * (((i + j + 2 : ℕ) : ℝ) *
          ((PowerSeries.coeff (i + j + 2)
            (PowerSeries.expand 2 two_ne_zero isotropicSeries) : ℚ) : ℝ)) = 12 := by
  simp [PowerSeries.coeff_expand, coeff_two_isotropicSeries]
  norm_num

/-- For `p(z²)` the form at `K = 5`, `ξ = (0, 2525, 0, -275, 0, 4)` is `-2013552`, twice the
value of the form of `p` at `(2525, -275, 4)`: only the coefficients of `z⁴, z⁶, …, z¹²`, that
is `p_2, …, p_6`, occur. -/
theorem noGoG_isoSq_form_neg :
    ∑ i ∈ Finset.range (5 + 1), ∑ j ∈ Finset.range (5 + 1),
        (fun i : ℕ ↦ if i = 1 then (2525 : ℝ) else if i = 3 then -275 else
          if i = 5 then 4 else 0) i *
          (fun i : ℕ ↦ if i = 1 then (2525 : ℝ) else if i = 3 then -275 else
            if i = 5 then 4 else 0) j * (((i + j + 2 : ℕ) : ℝ) *
          ((PowerSeries.coeff (i + j + 2)
            (PowerSeries.expand 2 two_ne_zero isotropicSeries) : ℚ) : ℝ)) = -2013552 := by
  simp [Finset.sum_range_succ, PowerSeries.coeff_expand, coeff_two_isotropicSeries,
    coeff_three_isotropicSeries, coeff_four_isotropicSeries, coeff_five_isotropicSeries,
    coeff_six_isotropicSeries]
  norm_num

/-- **The same in the variable `z = tanh K`.** The series `p(z²)` (the squaring substitution
`onsager_sq` of the Onsager files applied to `p`) is not of the class either. -/
theorem noGoG_isoSq_not_posLinType :
    ¬ noGoG_PosLinType (onsager_sq (noGoC_toFin isotropicSeries)) := by
  intro h
  rw [← noGoC_toFin_expand] at h
  obtain ⟨σ, hσ⟩ := noGoG_criterion h
  obtain ⟨r1, hr1, e1⟩ := hσ 1 (fun i ↦ if i = 1 then 1 else 0)
  obtain ⟨r2, hr2, e2⟩ := hσ 5 (fun i ↦ if i = 1 then 2525 else if i = 3 then -275 else
    if i = 5 then 4 else 0)
  rw [noGoG_form_toFin, noGoG_isoSq_form_pos] at e1
  rw [noGoG_form_toFin, noGoG_isoSq_form_neg] at e2
  exact noGoG_sign_contra hr1 hr2 (by norm_num) (by norm_num)
    (Complex.ofReal_injective e1) (Complex.ofReal_injective e2)

end Ising3D
