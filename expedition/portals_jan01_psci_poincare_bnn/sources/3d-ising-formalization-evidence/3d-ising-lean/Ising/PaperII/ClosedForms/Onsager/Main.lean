import Ising.PaperII.ClosedForms.Onsager.Type
import Ising.PaperII.ClosedForms.Onsager.Ext

/-!
# Stage NoGoH: the cubic lattice is not given by Onsager's formula with a real dispersion (leaf)

Notation. `z = tanh K`; `ψ = onsager_isoPressureSeries = ln 2 - (3/2) log(1 - z²) + p(z²)` is
the high-temperature series of the zero-field pressure of the nearest-neighbour Ising model on
`ℤ³`, `p = isotropicSeries = 3t² + 22t³ + (375/2)t⁴ + 1980t⁵ + 24044t⁶ + ⋯`. `⟨·⟩` is the
torus mean (`onsager_torusMean`), the constant term in the angles.

Onsager's formula for the square lattice is
`ln 2 + log cosh 2K + ½ ⟨log(1 - W (cos θ₁ + cos θ₂))⟩` with `W = 2z(1 - z²)/(1 + z²)²`.
The class (`noGoH_OnsagerShape α F`, frozen in `NoGoHDefs`):

`F = c + α log cosh 2K + Σ_i w_i ⟨log(1 - W a_i)⟩`,

with a complex constant `c`, a real parameter `α`, weights `w_i ≥ 0` and arbitrary Laurent
polynomials `a_i` that are real on the torus (`noGoG_SelfAdjoint`), in any number of angles and
with any number of terms. (The definition writes `⟨log(1 - W a)⟩` as
`⟨log((1 + z²)² - 2z(1 - z²) a)⟩ - 2 log(1 + z²)` and `log cosh 2K` as
`log(1 + z²) - log(1 - z²)`.)

The argument (`ANCHOR_NoGoH.md` of 3 December 2026; all constants re-derived with exact
arithmetic, `evidence/onsager_2026_12_03/check_NoGoH.py`, and then proved here):

1. `NoGoHLog`: from `P δ(log P) = δ P` for `P = (1 + z²)² - 2z(1 - z²) a`, the coefficients
   `λ_j = j [z^j] log P` are explicit integer polynomials in `a` for `j ≤ 12`;
2. `NoGoHCoeff`: `j [z^j] F = α ℓ_j + Σ_{n=1}^{j} T_{j,n} M_n` for `F` of the shape, with the
   moments `M_n = Σ_i w_i ⟨a_iⁿ⟩` (`noGoH_coeff_shape`);
3. `NoGoHMoments`: for `F = ψ` the triangular system gives `M_1 = M_3 = M_5 = M_7 = 0`,
   `M_2 = α - 3/4`, `M_4 = 3α - 51/16`, `M_6 = 10α - 441/32`, `M_8 = 35α - 15651/256`
   (`noGoH_moments`; from `p_1, …, p_4`);
4. `NoGoHPositivity`: the Hankel forms of the moments are nonnegative (stage NoGoG), so
   `M_4 ≥ 0` and `M_4 M_8 - M_6² ≥ 0`;
5. `NoGoHExclusion`: `M_4 < 0` for `α < 17/16`, and
   `M_4 M_8 - M_6² = 5α² - (4953/256) α + 20277/4096 < 0` for `17/16 ≤ α ≤ 7/2`;
6. `NoGoHExt`: with `p_5, p_6`, `M_10 = 126α - 142899/512`, `M_12 = 462α - 2691585/2048`, and
   the determinant of `[[M_4, M_6, M_8], [M_6, M_8, M_10], [M_8, M_10, M_12]]` is negative for
   `17/16 ≤ α ≤ 147/5`;
7. `NoGoHType`: the class is contained in `OnsagerType`.

## What is NOT covered

* `α > 147/5`: the positivity test built from the coefficients `p_2, …, p_6` of the library
  is passed (numerically, `check_NoGoH_output.txt`) for `α` above the largest root
  `29.4539…` of the cubic of step 6, so this method excludes nothing there. According to
  `ANCHOR_NoGoH.md`, experiments with longer published series, which are not in the library,
  move the bound far up; nothing of that is used or proved here.
* Weights of both signs, or complex weights: positivity is lost.
* Complex dispersions, or dispersions `a_i` that are not real on the torus.
* Elementary terms other than `α log cosh 2K` (and the constant), for example an independent
  multiple of `log(1 - z²)` or of `log(1 + z²)`: the class has ONE elementary parameter.
* Other symbols: the dependence on `z` is fixed to Onsager's `W = 2z(1 - z²)/(1 + z²)²`; a
  different function of the coupling in place of `W`, or symbols of higher degree in the
  dispersion, are not treated. (Stage NoGoG treats the linear symbols `1 - t a` for the
  reduced series `p`.)
* Other expansion variables, the anisotropic model, a magnetic field.
* The general question whether the pressure is of Onsager type (`OnsagerType`): open.

For the square lattice the shape with `α = 1`, one term, `w = ½`, `a = cos θ₁ + cos θ₂` IS
Onsager's solution; that statement is not formalised here.
-/

set_option autoImplicit false

namespace Ising3D

/-- **The pressure of the cubic Ising model is not given by Onsager's square-lattice formula
with an arbitrary real dispersion.** Summary of stage NoGoH. With `z = tanh K`,
`W = 2z(1 - z²)/(1 + z²)²` and `⟨·⟩` the torus mean, `noGoH_OnsagerShape α F` says

`F = c + α log cosh 2K + Σ_i w_i ⟨log(1 - W a_i)⟩`

with weights `w_i ≥ 0` and Laurent polynomials `a_i` real on the torus, in any number of
angles (Onsager's formula for the square lattice: `α = 1`, `w = ½`,
`a = cos θ₁ + cos θ₂`).

1. Every series of this shape is of Onsager type (`OnsagerType`).
2. For every real `α ≤ 7/2` the isotropic pressure series of the simple-cubic lattice is not
   of this shape (coefficients of `z¹, …, z⁸`; `p_1, …, p_4`).
3. In particular not for `α = 1`, `α = 3/2`, `α = 3`.
4. With `p_5` and `p_6` (coefficients up to `z¹²`): not for any `α ≤ 147/5 = 29.4`.

NOT covered: `α > 147/5` (the test with the coefficients of the library is passed above
`29.4539…`); weights of both signs or complex weights; complex dispersions or dispersions
that are not real on the torus; elementary terms other than `α log cosh 2K`; a function of
the coupling other than Onsager's `W`; other expansion variables. For the square lattice the
shape with `α = 1` is Onsager's solution (not formalised here). Whether the pressure of the
cubic lattice is of Onsager type in general remains open. -/
theorem noGoH_main :
    (∀ (α : ℝ) (F : MvPowerSeries (Fin 1) ℂ), noGoH_OnsagerShape α F → OnsagerType F) ∧
    (∀ α : ℝ, α ≤ 7 / 2 → ¬ noGoH_OnsagerShape α onsager_isoPressureSeries) ∧
    ¬ noGoH_OnsagerShape 1 onsager_isoPressureSeries ∧
    ¬ noGoH_OnsagerShape (3 / 2) onsager_isoPressureSeries ∧
    ¬ noGoH_OnsagerShape 3 onsager_isoPressureSeries ∧
    (∀ α : ℝ, α ≤ 147 / 5 → ¬ noGoH_OnsagerShape α onsager_isoPressureSeries) :=
  ⟨fun _ _ ↦ noGoH_onsagerShape_onsagerType, noGoH_not_onsagerShape,
    noGoH_not_onsagerShape_one, noGoH_not_onsagerShape_three_halves,
    noGoH_not_onsagerShape_three, noGoH_not_onsagerShape_ext⟩

end Ising3D
