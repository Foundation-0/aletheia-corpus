import Ising.Shared.Arithmetic.Integrality.PLocal
import Ising.PaperII.Automata.TransitionSystems.Kernel
import Ising.Shared.ClosedForms.Onsager.Definitions

/-!
# Stage NoGoC: conventions of the Frobenius-defect criterion (definitions only)

The definitions shared by the stages NoGoC, NoGoD, NoGoE and NoGoF. They are frozen: other
stages start from this file.

* `noGoC_Z2`: the ring `ℤ_(2)` of rationals with odd denominator, the library's subring
  `pLocal 2 Nat.prime_two` of `ℚ` (so that `DworkLog.lean` applies without glue).
* `noGoC_res k`: the residue modulo `2^k`, a total function `ℚ → ZMod (2^k)`, `q ↦ num · den⁻¹`.
  On `noGoC_Z2` it is a ring homomorphism (`noGoC_res_hom` in `NoGoCRes.lean`); its value at a
  rational with even denominator is not used.
* `noGoC_TwoDvd q`: `q ∈ 2 ℤ_(2)`, in the form `q / 2 ∈ ℤ_(2)` used in `DworkLog.lean`.
* `noGoC_AutoMod y`: the rational sequence `y` has values in `ℤ_(2)` and its residues modulo
  every power of two form a `2`-automatic sequence (finite `2`-kernel, stage AL). Existence of
  finite kernels only; no explicit systems or state bounds.
* `noGoC_defect F`: the Frobenius defect `F(z²) - 2 F(z)` of a rational series in one variable.
* `noGoC_toFin F`: a rational series in one variable as a complex series in the single coupling
  of `Fin 1`, coefficientwise.
* `noGoC_IntSym P`: every coefficient of the symbol `P` is an integer.
* `noGoC_OnsagerInt F`: `F` is of Onsager type (`OnsagerType`) with all symbols `noGoC_IntSym`;
  the multipliers and the constant are arbitrary complex numbers.
-/

set_option autoImplicit false

namespace Ising3D

/-- The ring `ℤ_(2)` of rationals with odd denominator (a subring of `ℚ`). -/
abbrev noGoC_Z2 : Subring ℚ := pLocal 2 Nat.prime_two

/-- The residue modulo `2^k` of a rational number `q` with odd denominator: `num · den⁻¹` in
`ℤ/2^k` (the value is not used when the denominator is even). -/
def noGoC_res (k : ℕ) (q : ℚ) : ZMod (2 ^ k) :=
  (q.num : ZMod (2 ^ k)) * ((q.den : ZMod (2 ^ k)))⁻¹

/-- `q ∈ 2 ℤ_(2)`. -/
def noGoC_TwoDvd (q : ℚ) : Prop :=
  q / 2 ∈ noGoC_Z2

/-- A rational sequence is `2`-integral and `2`-automatic modulo every power of two. -/
def noGoC_AutoMod (y : ℕ → ℚ) : Prop :=
  (∀ n, y n ∈ noGoC_Z2) ∧ ∀ k : ℕ, cubAL_IsAuto (cubAL_ofSeq fun n ↦ noGoC_res k (y n))

/-- The Frobenius defect `F(z²) - 2 F(z)` of a series in one variable. -/
noncomputable def noGoC_defect (F : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.expand 2 two_ne_zero F - 2 • F

/-- A rational series in one variable as a complex series in the single coupling of `Fin 1`. -/
noncomputable def noGoC_toFin (F : PowerSeries ℚ) : MvPowerSeries (Fin 1) ℂ :=
  fun e ↦ ((PowerSeries.coeff (e 0) F : ℚ) : ℂ)

/-- The symbol `P` has integer coefficients. -/
def noGoC_IntSym {n m : ℕ} (P : MvPolynomial (Fin n) (onsager_Angle m)) : Prop :=
  ∀ (e : Fin n →₀ ℕ) (b : Fin m →₀ ℤ), ∃ a : ℤ, (P.coeff e).coeff b = (a : ℂ)

/-- Onsager type with integer symbols (arbitrary complex multipliers and constant). -/
def noGoC_OnsagerInt {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) : Prop :=
  ∃ (m k : ℕ) (c : ℂ) (lam : Fin k → ℂ) (P : Fin k → MvPolynomial (Fin n) (onsager_Angle m)),
    (∀ i, MvPolynomial.constantCoeff (P i) = 1) ∧ (∀ i, noGoC_IntSym (P i)) ∧
      F = MvPowerSeries.C c + ∑ i, lam i • onsager_torusMean (onsager_log (P i))

end Ising3D
