import Ising.PaperII.ClosedForms.Criteria.Main

/-!
# Formulas of Onsager type with real linear symbols and weights of one sign: definitions

Request of 3 December 2026 (`evidence/onsager_2026_12_03/ANCHOR.md`): find a formula of Onsager
type for the isotropic zero-field pressure, or prove that there is none. The general case is
open (`ising3D_onsager_nogo_all_cases`). This file fixes a subclass that can be excluded by
positivity, for any number of angles.

A Laurent polynomial `a` in the angles is self-adjoint (`noGoG_SelfAdjoint`) if it takes real
values on the torus: the coefficient of `z^{-b}` is the complex conjugate of the coefficient of
`z^b`. For such `a` the torus means of the powers of `a` are the moments of a positive measure
on the real line (the distribution of `a(e^{iθ})` for uniform `θ`).

`noGoG_PosLinType F`: the series `F` in one coupling `t` is a constant plus a real multiple `s`
of a combination, with weights `w_i ≥ 0`, of torus means of `log(1 - t a_i)` with `a_i`
self-adjoint. Since `log ∏_j (1 - t a_j) = Σ_j log(1 - t a_j)`, the class contains the torus
means of `log P` for every `P` that is a product of such real linear factors (polynomials in
`t` with only real roots on the torus).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The Laurent polynomial `a` in `m` angles is real on the torus: the coefficient of `z^{-b}`
is the complex conjugate of the coefficient of `z^b`. -/
def noGoG_SelfAdjoint {m : ℕ} (a : onsager_Angle m) : Prop :=
  ∀ b : Fin m →₀ ℤ, a.coeff (-b) = (starRingEnd ℂ) (a.coeff b)

/-- The linear symbol `1 - t a`. -/
def noGoG_lin {m : ℕ} (a : onsager_Angle m) : MvPolynomial (Fin 1) (onsager_Angle m) :=
  1 - MvPolynomial.X 0 * MvPolynomial.C a

/-- **Real linear symbols, weights of one sign.** `F = c + s Σ_i w_i ⟨log(1 - t a_i)⟩` with a
real factor `s`, weights `w_i ≥ 0` and self-adjoint Laurent polynomials `a_i` in some number
`m` of angles; `⟨·⟩` is the torus mean. -/
def noGoG_PosLinType (F : MvPowerSeries (Fin 1) ℂ) : Prop :=
  ∃ (m k : ℕ) (c : ℂ) (s : ℝ) (w : Fin k → ℝ) (a : Fin k → onsager_Angle m),
    (∀ i, 0 ≤ w i) ∧ (∀ i, noGoG_SelfAdjoint (a i)) ∧
      F = MvPowerSeries.C c +
        ∑ i, ((s * w i : ℝ) : ℂ) • onsager_torusMean (onsager_log (noGoG_lin (a i)))

end

end Ising3D
