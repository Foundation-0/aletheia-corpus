import Ising.PaperII.ClosedForms.Frobenius.Res
import Ising.PaperII.ClosedForms.Parameters.Generic

/-!
# Stage NoGoC: the dictionary `ℚ⟦t⟧ → MvPowerSeries (Fin 1) ℂ`

`noGoC_toFin F` views a rational power series in one variable as a complex series in the single
coupling of `Fin 1`, the type on which `OnsagerType` is defined. This file collects its
elementary properties and the bridge to the dictionary `noGoA_ofPS` of stage NoGoA:

* `noGoC_coeff_toFin`, `noGoC_toFin_injective`;
* `noGoC_toFin_eq_ofPS`: `noGoC_toFin F = noGoA_ofPS (F with complex coefficients)`, and
  `noGoC_rename_toFin` for the passage back to one variable;
* it is additive and compatible with rational scalars and constants (`noGoC_toFin_add`,
  `noGoC_toFin_sub`, `noGoC_toFin_smul`, `noGoC_toFin_nsmul`, `noGoC_toFin_C`,
  `noGoC_toFin_zero`);
* `noGoC_toFin_expand`: `F(t²)` corresponds to the squaring substitution `onsager_sq`;
* `noGoC_toFin_defect`: the Frobenius defect `F(t²) - 2 F(t)` on the Onsager side.
-/

set_option autoImplicit false

namespace Ising3D

/-- The coefficients of `noGoC_toFin F`. -/
theorem noGoC_coeff_toFin (F : PowerSeries ℚ) (e : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff e (noGoC_toFin F) = ((PowerSeries.coeff (e 0) F : ℚ) : ℂ) :=
  rfl

/-- `noGoC_toFin F` is the series `noGoA_ofPS` of stage NoGoA attached to `F` with complex
coefficients. -/
theorem noGoC_toFin_eq_ofPS (F : PowerSeries ℚ) :
    noGoC_toFin F = noGoA_ofPS (PowerSeries.map (algebraMap ℚ ℂ) F) := by
  ext e
  have he : e = Finsupp.single 0 (e 0) := Finsupp.unique_single e
  rw [noGoC_coeff_toFin]
  conv_rhs => rw [he]
  rw [noGoA_coeff_ofPS, PowerSeries.coeff_map, eq_ratCast]

/-- Passing back to one variable: the renamed series is `F` with complex coefficients. -/
theorem noGoC_rename_toFin (F : PowerSeries ℚ) :
    MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) (noGoC_toFin F) =
      PowerSeries.map (algebraMap ℚ ℂ) F := by
  rw [noGoC_toFin_eq_ofPS, noGoA_rename_ofPS]

/-- `noGoC_toFin` is injective. -/
theorem noGoC_toFin_injective : Function.Injective noGoC_toFin := by
  intro F G h
  ext n
  have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) n)) h
  rw [noGoC_coeff_toFin, noGoC_coeff_toFin, Finsupp.single_eq_same] at h1
  exact_mod_cast h1

/-- `noGoC_toFin` maps `0` to `0`. -/
theorem noGoC_toFin_zero : noGoC_toFin 0 = 0 := by
  ext e
  rw [noGoC_coeff_toFin, map_zero, map_zero, Rat.cast_zero]

/-- `noGoC_toFin` is additive. -/
theorem noGoC_toFin_add (F G : PowerSeries ℚ) :
    noGoC_toFin (F + G) = noGoC_toFin F + noGoC_toFin G := by
  ext e
  rw [map_add, noGoC_coeff_toFin, noGoC_coeff_toFin, noGoC_coeff_toFin, map_add, Rat.cast_add]

/-- `noGoC_toFin` commutes with subtraction. -/
theorem noGoC_toFin_sub (F G : PowerSeries ℚ) :
    noGoC_toFin (F - G) = noGoC_toFin F - noGoC_toFin G := by
  ext e
  rw [map_sub, noGoC_coeff_toFin, noGoC_coeff_toFin, noGoC_coeff_toFin, map_sub, Rat.cast_sub]

/-- `noGoC_toFin` commutes with rational scalars. -/
theorem noGoC_toFin_smul (q : ℚ) (F : PowerSeries ℚ) :
    noGoC_toFin (q • F) = (q : ℂ) • noGoC_toFin F := by
  ext e
  rw [MvPowerSeries.coeff_smul, noGoC_coeff_toFin, noGoC_coeff_toFin, PowerSeries.coeff_smul,
    smul_eq_mul, Rat.cast_mul]

/-- `noGoC_toFin` commutes with multiplication by natural numbers. -/
theorem noGoC_toFin_nsmul (k : ℕ) (F : PowerSeries ℚ) :
    noGoC_toFin (k • F) = k • noGoC_toFin F := by
  ext e
  rw [map_nsmul, noGoC_coeff_toFin, noGoC_coeff_toFin, map_nsmul, nsmul_eq_mul, nsmul_eq_mul,
    Rat.cast_mul, Rat.cast_natCast]

/-- `noGoC_toFin` maps rational constants to constants. -/
theorem noGoC_toFin_C (q : ℚ) : noGoC_toFin (PowerSeries.C q) = MvPowerSeries.C (q : ℂ) := by
  classical
  ext e
  have he : e = 0 ↔ e 0 = 0 := by
    constructor
    · rintro rfl
      rfl
    · intro h
      rw [Finsupp.unique_single e]
      exact (Finsupp.single_eq_zero).mpr h
  rw [noGoC_coeff_toFin, PowerSeries.coeff_C, MvPowerSeries.coeff_C]
  simp only [he]
  split_ifs
  · rfl
  · exact Rat.cast_zero

/-- `F(t²)` corresponds to the squaring substitution of the Onsager files. -/
theorem noGoC_toFin_expand (F : PowerSeries ℚ) :
    noGoC_toFin (PowerSeries.expand 2 two_ne_zero F) = onsager_sq (noGoC_toFin F) := by
  rw [noGoC_toFin_eq_ofPS, noGoC_toFin_eq_ofPS, noGoA_sq_ofPS, PowerSeries.map_expand]

/-- **The Frobenius defect on the Onsager side**: `noGoC_defect F` corresponds to
`G(t²) - 2 G(t)` for `G = noGoC_toFin F`. -/
theorem noGoC_toFin_defect (F : PowerSeries ℚ) :
    noGoC_toFin (noGoC_defect F) = onsager_sq (noGoC_toFin F) - 2 • noGoC_toFin F := by
  rw [noGoC_defect, noGoC_toFin_sub, noGoC_toFin_expand, noGoC_toFin_nsmul]

end Ising3D
