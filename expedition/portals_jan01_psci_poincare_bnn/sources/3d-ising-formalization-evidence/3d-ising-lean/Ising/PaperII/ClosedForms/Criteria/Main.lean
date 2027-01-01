import Ising.Shared.ClosedForms.Criteria.GeneralNoGo
import Ising.PaperII.ClosedForms.Parameters.Main
import Ising.PaperII.ClosedForms.ZeroField.Main
import Ising.PaperII.ClosedForms.Decomposition.Main
import Ising.PaperII.ClosedForms.Automaticity.Main
import Ising.PaperII.ClosedForms.Defect.Main

/-!
# Closed forms of Onsager type for the Ising model on `ℤ³`: all cases in one statement

A series `F` in the couplings is of Onsager type (`OnsagerType`, `OnsagerDefs.lean`) if it is a
constant plus a finite `ℂ`-linear combination of torus means `(2π)^{-m} ∫ log P_i(t, e^{iθ}) dθ`
of logarithms of polynomials `P_i` in the couplings with Laurent-polynomial coefficients in `m`
angles, `P_i(0, z) = 1`. Onsager's solution of the square lattice has this form, with two
angles. `ising3D_onsager_nogo_all_cases` states what is proved for the nearest-neighbour model
on `ℤ³`, case by case; the table of cases with every individual statement is in the module
docstring of `NoGoAMain.lean`.

1. **More than one free parameter: excluded.** Three couplings and a field, three couplings,
   two couplings (at high and at low temperature), one coupling and a field
   (`ising3D_general_nogo`; further tied or frozen families in `noGoA_families`,
   `noGoA_slices`).
2. **The isotropic zero-field line, unconditionally.**
   * The partition function per site, the bulk unit and `e^p` are not of Onsager type
     (`noGoA_iso_observables`).
   * The pressure has no closed form by logarithms of algebraic functions
     (`noGoB_not_algLog_isoPressure`), and no formula of Onsager type whose integrands each
     depend on the angles through a single monomial, in particular none with one angle
     (`noGoB_iso_not_singleIntegrals`).
   * The pressure satisfies no linear differential equation of order at most two
     (`noGoA_iso_order_bound`).
3. **The one open case: the isotropic zero-field pressure, integrands in two or more
   independent angles.** A formula of Onsager type would make the pressure series D-finite of
   minimal order at least three, with a rational local expansion and rational exponents at the
   critical point, and an algebraic critical point if the high-temperature branch is singular
   there (`noGoA_iso_onsager_order`, `ising3D_iso_onsager_consequences`). Whether such a formula
   exists is not decided here, in either direction.
4. **The `2`-adic structure of the open case.** The pressure series is an elementary part,
   plus `½` times the torus mean of `log det 𝒜` (an Onsager-type term with three angles and an
   integer symbol), plus a series `F_int` whose coefficients are twice `2`-integral rationals and
   whose residues modulo every power of two are `2`-automatic (`noGoD_iso_decomposition`,
   `noGoD_Fint_two`, `noGoE_Fint_autoMod`). Its Frobenius defect `F₃(z²) - 2 F₃(z)` is
   `2`-automatic modulo every power of two (`noGoF_defect_autoMod`), which is the necessary
   condition that the restricted criterion `noGoC_criterion_integral` imposes on formulas with
   integer symbols; so that criterion excludes nothing on `ℤ³`. The pressure is of Onsager type
   exactly when `F_int` is (`noGoF_onsager_iff`, `noGoF_onsagerInt_iff`).

Every property proved for the isotropic series in items 2 and 4 is shared by Onsager's
square-lattice free energy, which is of Onsager type; so these properties cannot decide the
open case (research note `evidence/nogo_2026_12_02/RESEARCH_isotropic_onsager_routes.md`).
-/

open Filter Topology

set_option autoImplicit false

namespace Ising3D

/-- **Closed forms of Onsager type on `ℤ³`: all cases.** (1) No closed form of Onsager type
with more than one free parameter: three couplings and a field, three couplings, two couplings
at high and at low temperature, one coupling and a field. (2) On the isotropic zero-field line:
the partition function per site, the bulk unit and `e^p` are not of Onsager type; the pressure
is not a combination of logarithms of algebraic series, is not given by a formula of Onsager
type whose integrands each depend on the angles through one monomial, and satisfies no linear
differential equation of order at most two. (3) If the isotropic zero-field pressure were of
Onsager type (the open case), it would be D-finite of minimal order at least three, with a
rational local expansion and rational exponents at the critical point, and an algebraic
critical point if the high-temperature branch is singular there. (4) The pressure series is an
elementary part plus an Onsager-type term with integer symbol plus a series `F_int` in
`2ℤ_(2)⟦z⟧` that is `2`-automatic modulo every power of two; its Frobenius defect is
`2`-automatic modulo every power of two; and it is of Onsager type exactly when `F_int` is. -/
theorem ising3D_onsager_nogo_all_cases :
    (¬ OnsagerType (MvPowerSeries.map (algebraMap ℚ ℂ) genFld_freeEnergy) ∧
      ¬ OnsagerType onsager_pressureSeries ∧
      ¬ OnsagerType (MvPowerSeries.subst
        (fun j ↦ (MvPowerSeries.X (![0, 1, 1] j) : MvPowerSeries (Fin 2) ℂ))
        onsager_pressureSeries) ∧
      ¬ OnsagerType (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) ∧
      ¬ OnsagerType (MvPowerSeries.map (algebraMap ℚ ℂ) isoFld_freeEnergy)) ∧
    ((¬ OnsagerType (MvPowerSeries.C (2 : ℂ) * (PowerSeries.exp ℂ).subst
          (onsager_isoPressureSeries - MvPowerSeries.C (Real.log 2 : ℂ))) ∧
        ¬ OnsagerType ((PowerSeries.exp ℂ).subst (onsager_sq onsager_gl_isoFin)) ∧
        ¬ OnsagerType ((PowerSeries.exp ℂ).subst onsager_gl_isoFin)) ∧
      ¬ noGoB_AlgLog (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) onsager_isoPressureSeries) ∧
      (∀ (m k : ℕ) (c : ℂ) (lam : Fin k → ℂ)
        (P : Fin k → MvPolynomial (Fin 1) (onsager_Angle m)),
        (∀ i, MvPolynomial.constantCoeff (P i) = 1) → (∀ i, noGoB_OneMonomial (P i)) →
          onsager_isoPressureSeries ≠
            MvPowerSeries.C c + ∑ i, lam i • onsager_torusMean (onsager_log (P i))) ∧
      noGoA_NoOrderTwo
        (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) onsager_isoPressureSeries)) ∧
    (OnsagerType onsager_isoPressureSeries →
      (IsDFinite (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) onsager_isoPressureSeries) ∧
        (∃ m, 3 ≤ m ∧ combQI_IsMinOrder
          (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) onsager_isoPressureSeries) m) ∧
        IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) ∧
        ∃ m, 3 ≤ m ∧
          combQI_IsMinOrder (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) m) ∧
      HasRationalLocalExpansion reducedPressure criticalT ∧
      (∀ (g : ℝ → ℝ) (A θ : ℝ), AnalyticAt ℝ g criticalT → A ≠ 0 →
        Tendsto (fun t : ℝ ↦ (reducedPressure t - g t) / (criticalT - t) ^ θ)
          (𝓝[<] criticalT) (𝓝 A) → ∃ r : ℚ, (r : ℝ) = θ) ∧
      (HSingL → IsAlgebraic ℚ criticalT)) ∧
    (onsager_isoPressureSeries =
        MvPowerSeries.C (Real.log 2 : ℂ) -
          (3 / 2 : ℂ) • (PowerSeries.log ℂ).subst
            (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) +
          (1 / 2 : ℂ) • onsager_torusMean (onsager_log noGoD_P) + noGoC_toFin noGoD_Fint ∧
      (MvPolynomial.constantCoeff noGoD_P = 1 ∧ noGoC_IntSym noGoD_P) ∧
      (∀ n, noGoC_TwoDvd (PowerSeries.coeff n noGoD_Fint)) ∧
      (noGoC_AutoMod fun n ↦ PowerSeries.coeff n noGoD_Fint) ∧
      (noGoC_AutoMod fun n ↦ PowerSeries.coeff n (noGoC_defect cubAB_F3)) ∧
      (OnsagerType onsager_isoPressureSeries ↔ OnsagerType (noGoC_toFin noGoD_Fint)) ∧
      (noGoC_OnsagerInt onsager_isoPressureSeries ↔
        noGoC_OnsagerInt (noGoC_toFin noGoD_Fint))) :=
  ⟨⟨ising3D_general_nogo.1, ising3D_general_nogo.2.1, ising3D_general_nogo.2.2.1,
      ising3D_general_nogo.2.2.2.1, ising3D_general_nogo.2.2.2.2.1⟩,
    ⟨noGoA_iso_observables, noGoB_not_algLog_isoPressure,
      fun _ _ c lam P hP h ↦ noGoB_iso_not_singleIntegrals c lam P hP h,
      noGoA_iso_order_bound.2.2.1⟩,
    fun h ↦ ⟨noGoA_iso_onsager_order h, (ising3D_iso_onsager_consequences h).2⟩,
    ⟨noGoD_iso_decomposition, ⟨noGoD_P_constantCoeff, noGoD_P_intSym⟩, noGoD_Fint_two,
      noGoE_Fint_autoMod, noGoF_defect_autoMod, noGoF_onsager_iff, noGoF_onsagerInt_iff⟩⟩

end Ising3D
