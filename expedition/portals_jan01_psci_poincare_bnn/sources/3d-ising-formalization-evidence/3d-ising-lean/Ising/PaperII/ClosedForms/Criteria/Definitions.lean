import Ising.PaperII.ClosedForms.Onsager.Main

/-!
# Shapes of the solved planar lattices with arbitrary real dispersions: definitions

Round of 3 December 2026 (`evidence/onsager_2026_12_03/ANCHOR_NoGoK.md`). `NoGoHMain` excludes
Onsager's square-lattice formula with an arbitrary real dispersion and the elementary term
`α log cosh 2K`. This file fixes four further classes of the same kind, in the variable
`z = tanh K`, with `C = cosh 2K = (1 + z²)/(1 - z²)` and `S = sinh 2K = 2z/(1 - z²)`. In each
class the dispersions `a_i` are arbitrary Laurent polynomials that are real on the torus, in any
number of angles, the weights `w_i` are nonnegative and `α` is a real parameter:

`F = c + α E + Σ_i w_i ⟨log(1 - W a_i)⟩`.

* `noGoK_CoshThreeShape α`: Onsager's variable `W = S/C²` with `E = log cosh 3K`
  (`log(2 cosh 3K)` has the limits of the cubic pressure at both ends of the temperature axis).
* `noGoK_CubeShape α`: the variable `W = S/C³` with `E = log cosh 3K`.
* `noGoK_TriShape α`: the shape of the triangular-lattice solution, `W = S/(C³ + S³)`,
  `E = log(C³ + S³)`. The triangular lattice has six neighbours per site, as the cubic lattice;
  its solution (not formalised) is `α = ½`, one term, `w = ½`,
  `a = cos θ₁ + cos θ₂ + cos(θ₁ + θ₂)`.
* `noGoK_HexShape α`: the shape of the honeycomb-lattice solution, `W = S²/(C³ + 1)`,
  `E = log(C³ + 1)`.

Polynomial symbols: `(1 + z²)³ (1 - (S/C³) a) = (1 + z²)³ - 2z(1 - z²)² a`,
`(1 - z²)³ (C³ + S³ - S a) = (1 + z²)³ + 8z³ - 2z(1 - z²)² a` and
`(1 - z²)³ (C³ + 1 - S² a) = 2 (1 + 3z⁴ - 2z²(1 - z²) a)`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The series `log(1 + 3z²)`. -/
def noGoK_logThree : MvPowerSeries (Fin 1) ℂ :=
  (PowerSeries.log ℂ).subst
    ((3 : MvPowerSeries (Fin 1) ℂ) * (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2)

/-- The series `log cosh 3K = log(1 + 3z²) - (3/2) log(1 - z²)`, `z = tanh K`
(`cosh 3K = (1 + 3z²)/(1 - z²)^{3/2}`). -/
def noGoK_logCoshThree : MvPowerSeries (Fin 1) ℂ :=
  noGoK_logThree - (3 / 2 : ℂ) • noGoH_logMinus

/-- The symbol `(1 + z²)³ - 2z(1 - z²)² a` of the variable `W = S/C³`. -/
def noGoK_symCube {m : ℕ} (a : onsager_Angle m) : MvPolynomial (Fin 1) (onsager_Angle m) :=
  (1 + MvPolynomial.X 0 ^ 2) ^ 3 -
    2 * MvPolynomial.X 0 * (1 - MvPolynomial.X 0 ^ 2) ^ 2 * MvPolynomial.C a

/-- The series `log((1 + z²)³ + 8z³) = log(1 + (3z² + 8z³ + 3z⁴ + z⁶))`. -/
def noGoK_logTri : MvPowerSeries (Fin 1) ℂ :=
  (PowerSeries.log ℂ).subst
    ((3 : MvPowerSeries (Fin 1) ℂ) * (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2 +
      8 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 3 +
      3 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 4 +
      (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 6)

/-- The triangular symbol `(1 + z²)³ + 8z³ - 2z(1 - z²)² a`, which is
`(1 - z²)³ (C³ + S³ - S a)`. -/
def noGoK_symTri {m : ℕ} (a : onsager_Angle m) : MvPolynomial (Fin 1) (onsager_Angle m) :=
  (1 + MvPolynomial.X 0 ^ 2) ^ 3 + 8 * MvPolynomial.X 0 ^ 3 -
    2 * MvPolynomial.X 0 * (1 - MvPolynomial.X 0 ^ 2) ^ 2 * MvPolynomial.C a

/-- The series `log(1 + 3z⁴)`. -/
def noGoK_logHex : MvPowerSeries (Fin 1) ℂ :=
  (PowerSeries.log ℂ).subst
    ((3 : MvPowerSeries (Fin 1) ℂ) * (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 4)

/-- The honeycomb symbol `1 + 3z⁴ - 2z²(1 - z²) a`, which is
`(1 - z²)³ (C³ + 1 - S² a) / 2`. -/
def noGoK_symHex {m : ℕ} (a : onsager_Angle m) : MvPolynomial (Fin 1) (onsager_Angle m) :=
  1 + 3 * MvPolynomial.X 0 ^ 4 -
    2 * MvPolynomial.X 0 ^ 2 * (1 - MvPolynomial.X 0 ^ 2) * MvPolynomial.C a

/-- **Onsager's variable with the elementary term `α log cosh 3K`.**
`F = c + α log cosh 3K + Σ_i w_i ⟨log(1 - W a_i)⟩`, `W = S/C² = 2z(1 - z²)/(1 + z²)²`, with
weights `w_i ≥ 0` and Laurent polynomials `a_i` real on the torus. -/
def noGoK_CoshThreeShape (α : ℝ) (F : MvPowerSeries (Fin 1) ℂ) : Prop :=
  ∃ (m k : ℕ) (c : ℂ) (w : Fin k → ℝ) (a : Fin k → onsager_Angle m),
    (∀ i, 0 ≤ w i) ∧ (∀ i, noGoG_SelfAdjoint (a i)) ∧
      F = MvPowerSeries.C c + (α : ℂ) • noGoK_logCoshThree +
        ∑ i, ((w i : ℝ) : ℂ) •
          (onsager_torusMean (onsager_log (noGoH_sym (a i))) - (2 : ℂ) • noGoH_logPlus)

/-- **The variable `S/C³` with the elementary term `α log cosh 3K`.**
`F = c + α log cosh 3K + Σ_i w_i ⟨log(1 - W a_i)⟩`, `W = S/C³ = 2z(1 - z²)²/(1 + z²)³`, with
weights `w_i ≥ 0` and Laurent polynomials `a_i` real on the torus. -/
def noGoK_CubeShape (α : ℝ) (F : MvPowerSeries (Fin 1) ℂ) : Prop :=
  ∃ (m k : ℕ) (c : ℂ) (w : Fin k → ℝ) (a : Fin k → onsager_Angle m),
    (∀ i, 0 ≤ w i) ∧ (∀ i, noGoG_SelfAdjoint (a i)) ∧
      F = MvPowerSeries.C c + (α : ℂ) • noGoK_logCoshThree +
        ∑ i, ((w i : ℝ) : ℂ) •
          (onsager_torusMean (onsager_log (noGoK_symCube (a i))) - (3 : ℂ) • noGoH_logPlus)

/-- **The shape of the triangular-lattice solution with real dispersions.**
`F = c + α log(C³ + S³) + Σ_i w_i ⟨log(1 - W a_i)⟩`, `W = S/(C³ + S³)`, with weights `w_i ≥ 0`
and Laurent polynomials `a_i` real on the torus; `log(C³ + S³) = log((1 + z²)³ + 8z³) -
3 log(1 - z²)`. -/
def noGoK_TriShape (α : ℝ) (F : MvPowerSeries (Fin 1) ℂ) : Prop :=
  ∃ (m k : ℕ) (c : ℂ) (w : Fin k → ℝ) (a : Fin k → onsager_Angle m),
    (∀ i, 0 ≤ w i) ∧ (∀ i, noGoG_SelfAdjoint (a i)) ∧
      F = MvPowerSeries.C c + (α : ℂ) • (noGoK_logTri - (3 : ℂ) • noGoH_logMinus) +
        ∑ i, ((w i : ℝ) : ℂ) •
          (onsager_torusMean (onsager_log (noGoK_symTri (a i))) - noGoK_logTri)

/-- **The shape of the honeycomb-lattice solution with real dispersions.**
`F = c + α log(C³ + 1) + Σ_i w_i ⟨log(1 - W a_i)⟩`, `W = S²/(C³ + 1) = 2z²(1 - z²)/(1 + 3z⁴)`,
with weights `w_i ≥ 0` and Laurent polynomials `a_i` real on the torus;
`log(C³ + 1) = log 2 + log(1 + 3z⁴) - 3 log(1 - z²)`, and the constant is absorbed in `c`. -/
def noGoK_HexShape (α : ℝ) (F : MvPowerSeries (Fin 1) ℂ) : Prop :=
  ∃ (m k : ℕ) (c : ℂ) (w : Fin k → ℝ) (a : Fin k → onsager_Angle m),
    (∀ i, 0 ≤ w i) ∧ (∀ i, noGoG_SelfAdjoint (a i)) ∧
      F = MvPowerSeries.C c + (α : ℂ) • (noGoK_logHex - (3 : ℂ) • noGoH_logMinus) +
        ∑ i, ((w i : ℝ) : ℂ) •
          (onsager_torusMean (onsager_log (noGoK_symHex (a i))) - noGoK_logHex)

end

end Ising3D
