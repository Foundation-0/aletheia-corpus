import Ising.PaperII.ClosedForms.Onsager.Moments
import Ising.PaperII.ClosedForms.Onsager.Positivity

/-!
# Stage NoGoH, part 5: the cubic lattice is not of Onsager's shape for `α ≤ 7/2`

Suppose the isotropic pressure series of the simple-cubic Ising model were of Onsager's shape
with the parameter `α` (`noGoH_OnsagerShape α onsager_isoPressureSeries`): weights `w_i ≥ 0`,
dispersions `a_i` real on the torus, any number of angles. Then

* the moments are forced (`noGoH_moments`): `M_4 = 3α - 51/16`, `M_6 = 10α - 441/32`,
  `M_8 = 35α - 15651/256`;
* the matrix `[[M_4, M_6], [M_6, M_8]]` is positive semidefinite (`noGoH_iso_form`, from
  `noGoH_form_two_real`).

Hence (`noGoH_iso_constraints`) `3α - 51/16 ≥ 0` and
`M_4 M_8 - M_6² = 5α² - (4953/256) α + 20277/4096 ≥ 0`. The first fails for `α < 17/16`. The
quadratic has the roots `0.2755…` and `3.5940…`; it equals
`5 (α - 17/16)(α - 7/2) + (887/256) α - 55883/4096`, which is negative for
`17/16 ≤ α ≤ 7/2`. So there is no such representation for `α ≤ 7/2`
(`noGoH_not_onsagerShape`), in particular for `α = 1` (the coefficient of `log cosh 2K` in
Onsager's formula for the square lattice), `α = 3/2` and `α = 3`.

Only `p_1 = 0`, `p_2 = 3`, `p_3 = 22`, `p_4 = 375/2` enter.
-/

set_option autoImplicit false

namespace Ising3D

/-- If the pressure series of the cubic lattice is of Onsager's shape with the parameter `α`,
then the quadratic form of the matrix `[[M_4, M_6], [M_6, M_8]]`,
`M_4 = 3α - 51/16`, `M_6 = 10α - 441/32`, `M_8 = 35α - 15651/256`, is nonnegative. -/
theorem noGoH_iso_form {α : ℝ} (h : noGoH_OnsagerShape α onsager_isoPressureSeries)
    (x y : ℝ) :
    0 ≤ x * x * (3 * α - 51 / 16) + y * y * (35 * α - 15651 / 256) +
      2 * (x * y) * (10 * α - 441 / 32) := by
  obtain ⟨m, k, c, w, a, hw, ha, hF⟩ := h
  obtain ⟨-, -, -, h4, -, h6, -, h8⟩ := noGoH_moments hF
  exact noGoH_form_two_real hw ha h4 h6 h8 x y

/-- **Necessary conditions on `α`.** If the pressure series of the cubic lattice is of
Onsager's shape with the parameter `α`, then `M_4 = 3α - 51/16 ≥ 0` and
`M_4 M_8 - M_6² = 5α² - (4953/256) α + 20277/4096 ≥ 0`. -/
theorem noGoH_iso_constraints {α : ℝ} (h : noGoH_OnsagerShape α onsager_isoPressureSeries) :
    0 ≤ 3 * α - 51 / 16 ∧ 0 ≤ 5 * α ^ 2 - 4953 / 256 * α + 20277 / 4096 := by
  obtain ⟨h1, h2⟩ := noGoH_psd_two (noGoH_iso_form h)
  refine ⟨h1, ?_⟩
  have e : (3 * α - 51 / 16) * (35 * α - 15651 / 256) - (10 * α - 441 / 32) ^ 2 =
      5 * α ^ 2 - 4953 / 256 * α + 20277 / 4096 := by ring
  rw [← e]
  exact h2

/-- **The cubic lattice is not of Onsager's shape for `α ≤ 7/2`.** For every real `α ≤ 7/2`
the isotropic pressure series of the simple-cubic Ising model, in `z = tanh K`, is not
`c + α log cosh 2K + Σ_i w_i ⟨log(1 - W a_i)⟩`, `W = 2z(1 - z²)/(1 + z²)²`, with weights
`w_i ≥ 0` and Laurent polynomials `a_i` real on the torus, for any number of angles and of
terms. The proof compares the coefficients of `z¹, …, z⁸` (`p_1, …, p_4`). -/
theorem noGoH_not_onsagerShape :
    ∀ α : ℝ, α ≤ 7 / 2 → ¬ noGoH_OnsagerShape α onsager_isoPressureSeries := by
  intro α hα h
  obtain ⟨h4, hq⟩ := noGoH_iso_constraints h
  have h17 : 0 ≤ α - 17 / 16 := by linarith
  have h72 : 0 ≤ 7 / 2 - α := by linarith
  have e : 5 * α ^ 2 - 4953 / 256 * α + 20277 / 4096 =
      -(5 * ((α - 17 / 16) * (7 / 2 - α))) + (887 / 256 * α - 55883 / 4096) := by ring
  have h5 := mul_nonneg h17 h72
  linarith

/-- The cubic lattice is not of Onsager's shape with `α = 1`, the coefficient of
`log cosh 2K` in Onsager's formula for the square lattice. -/
theorem noGoH_not_onsagerShape_one : ¬ noGoH_OnsagerShape 1 onsager_isoPressureSeries :=
  noGoH_not_onsagerShape 1 (by norm_num)

/-- The cubic lattice is not of Onsager's shape with `α = 3/2`. -/
theorem noGoH_not_onsagerShape_three_halves :
    ¬ noGoH_OnsagerShape (3 / 2) onsager_isoPressureSeries :=
  noGoH_not_onsagerShape (3 / 2) (by norm_num)

/-- The cubic lattice is not of Onsager's shape with `α = 3`. -/
theorem noGoH_not_onsagerShape_three : ¬ noGoH_OnsagerShape 3 onsager_isoPressureSeries :=
  noGoH_not_onsagerShape 3 (by norm_num)

end Ising3D
