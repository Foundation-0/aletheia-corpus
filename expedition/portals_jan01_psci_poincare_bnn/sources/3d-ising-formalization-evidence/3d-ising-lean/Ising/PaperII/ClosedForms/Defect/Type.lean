import Ising.PaperII.ClosedForms.Frobenius.Main
import Ising.PaperII.ClosedForms.Decomposition.Main
import Ising.Shared.Arithmetic.MeromorphicFunctions.Series

/-!
# Stage NoGoF: the pressure series is of Onsager type exactly when its interacting part is

Stage NoGoD writes the isotropic zero-field pressure series as

`ψ = ln 2 - (3/2) log(1 - t²) + ½ TM log det 𝒜 + F_int` (`noGoD_iso_decomposition`).

The first three terms are of Onsager type with integer symbols: a constant, a multiple of the
logarithm of the polynomial `1 - t²` (both handled by `noGoC_int_add_elem_iff`), and `½` times
the torus mean of `log det 𝒜` (`noGoF_pfPart_onsagerInt`). The Onsager classes are closed
under sums and scalar multiples (stage NoGoC, part C-h), so adding a member of a class does not
change membership (`noGoC_type_add_iff`, `noGoC_int_add_iff`). Hence:

* `noGoF_onsager_iff`: `ψ` is of Onsager type if and only if `F_int` is;
* `noGoF_onsagerInt_iff`: the same with integer symbols;
* `noGoF_onsager_iff_F3`, `noGoF_onsagerInt_iff_F3`: the same for `c₀ + F₃` with an arbitrary
  constant `c₀`, the form to which the restricted criterion `noGoC_criterion_integral` applies
  at `F₀ = F₃`;
* `noGoF_isoPressure_eq_toFin`: the pressure series itself is `ln 2 + F₀` with the rational
  series `F₀ = artMerPQ = -(3/2) log(1 - z²) + F₃(z)` of the library, so the criterion also
  applies to it directly.

These are equivalences between open statements. Nothing in this file asserts or denies that
the pressure series is of Onsager type.
-/

set_option autoImplicit false

namespace Ising3D

/-! ### The Pfaffian term -/

/-- The Pfaffian term `½ TM log det 𝒜` of the decomposition is of Onsager type with an integer
symbol. -/
theorem noGoF_pfPart_onsagerInt :
    noGoC_OnsagerInt ((1 / 2 : ℂ) • onsager_torusMean (onsager_log noGoD_P)) :=
  noGoC_int_smul (noGoC_int_torusMean_log noGoD_P noGoD_P_constantCoeff noGoD_P_intSym) _

/-! ### The pressure series and `F₃` -/

/-- The isotropic pressure series is `ln 2 - (3/2) log(1 - t²) + F₃(t)`, with `F₃` in the
dictionary `noGoC_toFin`. -/
theorem noGoF_isoPressure_eq_F3 :
    onsager_isoPressureSeries =
      MvPowerSeries.C (Real.log 2 : ℂ) -
        (3 / 2 : ℂ) • (PowerSeries.log ℂ).subst
          (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) +
        noGoC_toFin cubAB_F3 := by
  rw [noGoA_isoPressure_eq, noGoD_toFin_F3]

/-- The isotropic pressure series is `ln 2` plus a rational series: `ψ = ln 2 + F₀` with
`F₀ = artMerPQ = ∑_{n ≥ 2 even} (3/n) zⁿ + F₃(z)`, the rational pressure series of the library
(`∑_{n ≥ 2 even} (3/n) zⁿ = -(3/2) log(1 - z²)`). This is the form `c₀ + F₀` of the restricted
criterion. -/
theorem noGoF_isoPressure_eq_toFin :
    onsager_isoPressureSeries = MvPowerSeries.C (Real.log 2 : ℂ) + noGoC_toFin artMerPQ := by
  have h : noGoA_ofPS (artMerP - PowerSeries.C (Real.log 2 : ℂ)) =
      onsager_isoPressureSeries - MvPowerSeries.C (Real.log 2 : ℂ) := by
    rw [← noGoA_ofPS_rename onsager_isoPressureSeries, noGoA_rename_isoPressure,
      ← noGoA_ofPS_C]
    exact map_sub _ _ _
  rw [noGoC_toFin_eq_ofPS, artMer_map_PQ, h, add_sub_cancel]

/-- The rational pressure series of the library is the elementary series plus `F₃`. -/
theorem noGoF_PQ_eq :
    artMerPQ =
      (PowerSeries.mk fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℚ) else 0) + cubAB_F3 := by
  rw [artMerPQ, artMerFQ, cubAB_F3_eq]

/-! ### The equivalences -/

/-- The pressure series is of Onsager type if and only if `c₀ + F₃` is, for every constant
`c₀`. -/
theorem noGoF_onsager_iff_F3 (c₀ : ℂ) :
    OnsagerType onsager_isoPressureSeries ↔
      OnsagerType (MvPowerSeries.C c₀ + noGoC_toFin cubAB_F3) := by
  rw [noGoF_isoPressure_eq_F3, sub_eq_add_neg, ← neg_smul, noGoA_type_add_elem_iff, add_comm,
    noGoC_type_add_iff _ (noGoC_int_type (noGoC_int_C c₀))]

/-- The pressure series is of Onsager type with integer symbols if and only if `c₀ + F₃` is,
for every constant `c₀`: the hypothesis of the restricted criterion
`noGoC_criterion_integral` at `F₀ = F₃`. -/
theorem noGoF_onsagerInt_iff_F3 (c₀ : ℂ) :
    noGoC_OnsagerInt onsager_isoPressureSeries ↔
      noGoC_OnsagerInt (MvPowerSeries.C c₀ + noGoC_toFin cubAB_F3) := by
  rw [noGoF_isoPressure_eq_F3, sub_eq_add_neg, ← neg_smul, noGoC_int_add_elem_iff, add_comm,
    noGoC_int_add_iff _ (noGoC_int_C c₀)]

/-- **The pressure series is of Onsager type if and only if its interacting part is.** In the
decomposition `ψ = ln 2 - (3/2) log(1 - t²) + ½ TM log det 𝒜 + F_int` the first three terms are
of Onsager type, and the class is closed under sums and scalar multiples. Neither side of the
equivalence is asserted. -/
theorem noGoF_onsager_iff :
    OnsagerType onsager_isoPressureSeries ↔ OnsagerType (noGoC_toFin noGoD_Fint) := by
  rw [noGoD_iso_decomposition, sub_eq_add_neg, ← neg_smul, add_assoc, noGoA_type_add_elem_iff,
    add_comm, noGoC_type_add_iff _ (noGoC_int_type noGoF_pfPart_onsagerInt)]

/-- The same with integer symbols: the pressure series is of Onsager type with integer symbols
if and only if `F_int` is. Neither side of the equivalence is asserted. -/
theorem noGoF_onsagerInt_iff :
    noGoC_OnsagerInt onsager_isoPressureSeries ↔ noGoC_OnsagerInt (noGoC_toFin noGoD_Fint) := by
  rw [noGoD_iso_decomposition, sub_eq_add_neg, ← neg_smul, add_assoc, noGoC_int_add_elem_iff,
    add_comm, noGoC_int_add_iff _ noGoF_pfPart_onsagerInt]

end Ising3D
