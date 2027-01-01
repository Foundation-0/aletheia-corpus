import Ising.PaperII.ClosedForms.Defect.Pressure

/-!
# Stage NoGoF: the verdict of the Frobenius-defect test for the cubic lattice (leaf)

Notation. `ψ = onsager_isoPressureSeries` is the isotropic zero-field pressure series of the
nearest-neighbour Ising model on `ℤ³` in `t = tanh K`, and `F₃ = cubAB_F3` is its
non-elementary part: `ψ = ln 2 - (3/2) log(1 - t²) + F₃(t)` (`noGoF_isoPressure_eq_F3`). The
Frobenius defect of a rational series in one variable is `noGoC_defect F = F(z²) - 2 F(z)`,
`ℤ_(2)` is `noGoC_Z2` (rationals with odd denominator), and `noGoC_AutoMod y` says that the
rational sequence `y` is `2`-integral and that its residues modulo every power of two form a
`2`-automatic sequence (a finite `2`-kernel; existence only, no explicit automaton).

The test. By the restricted criterion of stage NoGoC (`noGoC_criterion_integral`), if `c₀ + F₀`
is of Onsager type with integer symbols (`noGoC_OnsagerInt`) and the defect of the rational
series `F₀` is `2`-integral, then that defect is `2`-automatic modulo every power of two. A
series failing this would have no such formula (`noGoC_not_onsagerInt`).

Files of the stage:

* `NoGoFDefect`: `noGoF_Fpf_defect`, `noGoF_defect_autoMod`, `noGoF_defect_two`,
  `noGoF_half_defect_autoMod`, `noGoF_defect_E`, `noGoF_mod_four`;
* `NoGoFType`: `noGoF_onsager_iff`, `noGoF_onsagerInt_iff` and their forms for `c₀ + F₃`;
* `NoGoFPressure`: `noGoF_pressure_criterion`, `noGoF_pressure_defect_autoMod` (the criterion
  applied to `ψ` itself, in every admissible form `c₀ + F₀`);
* this file: the summaries `noGoF_main`, `noGoF_frobenius_test_passes`,
  `noGoF_criterion_no_exclusion`.

In words. The Frobenius-defect test passes for the cubic lattice, so the restricted criterion
excludes no formula there. The pressure series is an elementary part, plus one Onsager-type
term with an integer symbol (`½` times the torus mean of `log det 𝒜`, three angles), plus a
series `F_int ∈ 2 ℤ_(2)⟦z⟧` that is `2`-automatic modulo every power of two
(`noGoD_iso_decomposition`, `noGoD_Fint_two`, `noGoE_Fint_autoMod`); and it is of Onsager type
exactly when `F_int` is (`noGoF_onsager_iff`; with integer symbols `noGoF_onsagerInt_iff`).

## What this does and does not show

* The `2`-adic Frobenius test passes: the defect of `F₃`, and the defect of the rational part
  of `ψ`, are `2`-integral and `2`-automatic modulo every power of two.
* Every `2`-adic congruence property of this kind is satisfied: `2`-integrality of the defect
  (indeed divisibility by two for `F₃`) and a finite `2`-kernel of its residues modulo `2^k`,
  for every `k`.
* The open case of the no-go theorem (an Onsager-type formula with integrands in two or more
  independent angles on the isotropic zero-field line) is not decided by it.

Whether the isotropic zero-field pressure series is of Onsager type remains open in both
directions: this stage proves neither that it is nor that it is not.
-/

set_option autoImplicit false

namespace Ising3D

/-- **The `2`-adic Onsager structure of the cubic pressure.** The isotropic pressure series is
an elementary part, plus one Onsager-type term with an integer symbol and multiplier `½`, plus a
series `F_int ∈ 2 ℤ_(2)⟦z⟧` that is `2`-automatic modulo every power of two; its Frobenius defect
is `2`-automatic modulo every power of two, so the restricted Frobenius criterion is satisfied.

In words: the Frobenius-defect test passes for the cubic lattice, so the restricted criterion
`noGoC_criterion_integral` excludes no formula there; and the pressure series is of Onsager
type exactly when the series `F_int` is. Neither side of this equivalence is proved or
refuted. -/
theorem noGoF_main :
    (onsager_isoPressureSeries =
      MvPowerSeries.C (Real.log 2 : ℂ) -
        (3 / 2 : ℂ) • (PowerSeries.log ℂ).subst
          (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) +
        (1 / 2 : ℂ) • onsager_torusMean (onsager_log noGoD_P) + noGoC_toFin noGoD_Fint) ∧
    MvPolynomial.constantCoeff noGoD_P = 1 ∧ noGoC_IntSym noGoD_P ∧
    (∀ n, noGoC_TwoDvd (PowerSeries.coeff n noGoD_Fint)) ∧
    (noGoC_AutoMod fun n ↦ PowerSeries.coeff n noGoD_Fint) ∧
    (noGoC_AutoMod fun n ↦ PowerSeries.coeff n (noGoC_defect cubAB_F3)) ∧
    (OnsagerType onsager_isoPressureSeries ↔ OnsagerType (noGoC_toFin noGoD_Fint)) :=
  ⟨noGoD_iso_decomposition, noGoD_P_constantCoeff, noGoD_P_intSym, noGoD_Fint_two,
    noGoE_Fint_autoMod, noGoF_defect_autoMod, noGoF_onsager_iff⟩

/-- **The Frobenius-defect test passes for the cubic lattice.** For the cubic-lattice series
`F₃ = cubAB_F3` and the library's pressure series `ψ = onsager_isoPressureSeries`:

1. `ψ = ln 2 - (3/2) log(1 - t²) + F₃(t)`;
2. the decomposition `ψ = ln 2 - (3/2) log(1 - t²) + ½ TM log det 𝒜 + F_int`;
3. `F_int ∈ 2 ℤ_(2)⟦z⟧`;
4. `F_int` is `2`-automatic modulo every power of two;
5. the Frobenius defect `F₃(z²) - 2 F₃(z)` lies in `2 ℤ_(2)⟦z⟧`, in particular it is
   `2`-integral;
6. the defect of `F₃` is `2`-automatic modulo every power of two;
7. `ψ = ln 2 + F₀` with the rational series `F₀ = artMerPQ`
   (`= -(3/2) log(1 - z²) + F₃(z)`), the form to which the restricted criterion applies;
8. the defect of `F₀` is `2`-integral and `2`-automatic modulo every power of two.

So the conclusion of the restricted criterion `noGoC_criterion_integral` holds for the cubic
lattice without any hypothesis on Onsager type; the test gives no information on whether `ψ` is
of Onsager type. -/
theorem noGoF_frobenius_test_passes :
    (onsager_isoPressureSeries =
      MvPowerSeries.C (Real.log 2 : ℂ) -
        (3 / 2 : ℂ) • (PowerSeries.log ℂ).subst
          (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) +
        noGoC_toFin cubAB_F3) ∧
    (onsager_isoPressureSeries =
      MvPowerSeries.C (Real.log 2 : ℂ) -
        (3 / 2 : ℂ) • (PowerSeries.log ℂ).subst
          (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) +
        (1 / 2 : ℂ) • onsager_torusMean (onsager_log noGoD_P) + noGoC_toFin noGoD_Fint) ∧
    (∀ n, noGoC_TwoDvd (PowerSeries.coeff n noGoD_Fint)) ∧
    (noGoC_AutoMod fun n ↦ PowerSeries.coeff n noGoD_Fint) ∧
    (∀ n, noGoC_TwoDvd (PowerSeries.coeff n (noGoC_defect cubAB_F3))) ∧
    (noGoC_AutoMod fun n ↦ PowerSeries.coeff n (noGoC_defect cubAB_F3)) ∧
    (onsager_isoPressureSeries = MvPowerSeries.C (Real.log 2 : ℂ) + noGoC_toFin artMerPQ) ∧
    (noGoC_AutoMod fun n ↦ PowerSeries.coeff n (noGoC_defect artMerPQ)) :=
  ⟨noGoF_isoPressure_eq_F3, noGoD_iso_decomposition, noGoD_Fint_two, noGoE_Fint_autoMod,
    noGoF_defect_two, noGoF_defect_autoMod, noGoF_isoPressure_eq_toFin,
    noGoF_pressure_defect_autoMod⟩

/-- **The restricted criterion excludes nothing for the cubic lattice.**

1. The conclusion of `noGoC_criterion_integral` at `F₀ = F₃` holds with no hypothesis: the
   defect of `F₃` is `2`-integral and `2`-automatic modulo every power of two. Hence
   `noGoC_not_onsagerInt` can never be applied to `F₃`, and the criterion cannot be used to
   refute `noGoC_OnsagerInt onsager_isoPressureSeries` (`noGoF_onsagerInt_iff_F3` identifies
   this property with the hypothesis of the criterion at `F₀ = F₃`; `noGoF_pressure_criterion`
   is the same statement for every way of writing the pressure series as `c₀ + F₀`).
2. The pressure series is of Onsager type if and only if its interacting part `F_int` is.
3. The same with integer symbols.

Both sides of the equivalences 2 and 3 are open: this theorem does not say that the pressure
series is of Onsager type, and it does not say that it is not. -/
theorem noGoF_criterion_no_exclusion :
    (noGoC_AutoMod fun n ↦ PowerSeries.coeff n (noGoC_defect cubAB_F3)) ∧
    (OnsagerType onsager_isoPressureSeries ↔ OnsagerType (noGoC_toFin noGoD_Fint)) ∧
    (noGoC_OnsagerInt onsager_isoPressureSeries ↔
      noGoC_OnsagerInt (noGoC_toFin noGoD_Fint)) :=
  ⟨noGoF_defect_autoMod, noGoF_onsager_iff, noGoF_onsagerInt_iff⟩

end Ising3D
