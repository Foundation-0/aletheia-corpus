import Ising.PaperII.ClosedForms.RealSymbols.Main

/-!
# Onsager's square-lattice formula with an arbitrary real dispersion: definitions

Request of 3 December 2026 (`evidence/onsager_2026_12_03/ANCHOR_NoGoH.md`). Onsager's formula
for the square lattice is, with `z = tanh K`,

`ψ = log 2 + log cosh 2K + ½ ⟨log(1 - W (cos θ₁ + cos θ₂))⟩`, `W = 2z(1 - z²)/(1 + z²)²`,

and `(1 + z²)² (1 - W a) = (1 + z²)² - 2z(1 - z²) a`. This file fixes the class obtained by
replacing the dispersion `cos θ₁ + cos θ₂` by arbitrary Laurent polynomials that are real on the
torus, in any number of angles, with nonnegative weights, and the coefficient of `log cosh 2K`
by a real parameter `α`.

* `noGoH_sym a`: the symbol `(1 + z²)² - 2z(1 - z²) a`.
* `noGoH_logPlus`, `noGoH_logMinus`: the series `log(1 + z²)`, `log(1 - z²)`;
  `log cosh 2K = log(1 + z²) - log(1 - z²)`.
* `noGoH_OnsagerShape α F`:
  `F = c + α log cosh 2K + Σ_i w_i (⟨log((1 + z²)² - 2z(1 - z²) a_i)⟩ - 2 log(1 + z²))`,
  i.e. `F = c + α log cosh 2K + Σ_i w_i ⟨log(1 - W a_i)⟩`, with `w_i ≥ 0` and `a_i` real on the
  torus. Onsager's formula is the case `α = 1`, one term, `w = ½`, `a = cos θ₁ + cos θ₂`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- Onsager's symbol `(1 + z²)² - 2z(1 - z²) a` for the dispersion `a`. -/
def noGoH_sym {m : ℕ} (a : onsager_Angle m) : MvPolynomial (Fin 1) (onsager_Angle m) :=
  (1 + MvPolynomial.X 0 ^ 2) ^ 2 -
    2 * MvPolynomial.X 0 * (1 - MvPolynomial.X 0 ^ 2) * MvPolynomial.C a

/-- The series `log(1 + z²)`. -/
def noGoH_logPlus : MvPowerSeries (Fin 1) ℂ :=
  (PowerSeries.log ℂ).subst ((MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2)

/-- The series `log(1 - z²)`. -/
def noGoH_logMinus : MvPowerSeries (Fin 1) ℂ :=
  (PowerSeries.log ℂ).subst (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2)

/-- **Onsager's shape with real dispersions.**
`F = c + α log cosh 2K + Σ_i w_i (⟨log((1 + z²)² - 2z(1 - z²) a_i)⟩ - 2 log(1 + z²))` with
weights `w_i ≥ 0` and Laurent polynomials `a_i` real on the torus, in some number `m` of
angles; `z = tanh K`. -/
def noGoH_OnsagerShape (α : ℝ) (F : MvPowerSeries (Fin 1) ℂ) : Prop :=
  ∃ (m k : ℕ) (c : ℂ) (w : Fin k → ℝ) (a : Fin k → onsager_Angle m),
    (∀ i, 0 ≤ w i) ∧ (∀ i, noGoG_SelfAdjoint (a i)) ∧
      F = MvPowerSeries.C c + (α : ℂ) • (noGoH_logPlus - noGoH_logMinus) +
        ∑ i, ((w i : ℝ) : ℂ) •
          (onsager_torusMean (onsager_log (noGoH_sym (a i))) - (2 : ℂ) • noGoH_logPlus)

end

end Ising3D
