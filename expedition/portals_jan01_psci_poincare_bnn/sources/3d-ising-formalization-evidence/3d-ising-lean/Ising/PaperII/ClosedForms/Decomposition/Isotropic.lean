import Ising.PaperII.ClosedForms.Decomposition.Symbol
import Ising.PaperII.ClosedForms.Parameters.Isotropic
import Ising.PaperII.Cubic.Lattices.Bridge

/-!
# Stage NoGoD: the decomposition of the isotropic pressure series

The library's isotropic zero-field pressure series `onsager_isoPressureSeries` in `t = tanh K`
is `ln 2 - (3/2) log(1 - t²) + F₃(t)` (`noGoA_isoPressure_eq` of stage NoGoA and
`noGoD_toFin_F3`). With `F₃ = F_pf + F_int` (`noGoD_F3_eq`) and `TM log det 𝒜 = 2 F_pf`
(`noGoD_torusMean_log`) this gives

`ψ = ln 2 - (3/2) log(1 - t²) + ½ TM log det 𝒜 + F_int` (`noGoD_iso_decomposition`):

an elementary part, one Onsager-type term with an integer symbol and multiplier `½`, and the
interacting part `F_int ∈ 2 ℤ_(2)⟦z⟧` (`noGoD_Fint_two` in `NoGoDStab.lean`).

The dictionary `noGoC_toFin` (a rational series in one variable as a complex series in the
single coupling of `Fin 1`) is linked to `noGoA_ofPS` of stage NoGoA by `noGoD_toFin_eq_ofPS`.
-/

set_option autoImplicit false

namespace Ising3D

/-! ### The dictionary `noGoC_toFin` -/

/-- The coefficients of `noGoC_toFin F`: `[t_0^{e_0}] noGoC_toFin F = [z^{e_0}] F`. -/
theorem noGoD_coeff_toFin (F : PowerSeries ℚ) (e : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff e (noGoC_toFin F) = ((PowerSeries.coeff (e 0) F : ℚ) : ℂ) := rfl

/-- `noGoC_toFin` is the dictionary `noGoA_ofPS` of stage NoGoA applied to the complexified
series. -/
theorem noGoD_toFin_eq_ofPS (F : PowerSeries ℚ) :
    noGoC_toFin F = noGoA_ofPS (PowerSeries.map (algebraMap ℚ ℂ) F) := by
  ext e
  obtain ⟨N, rfl⟩ : ∃ N, e = Finsupp.single 0 N :=
    ⟨e 0, Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]⟩
  rw [noGoD_coeff_toFin, noGoA_coeff_ofPS, PowerSeries.coeff_map, Finsupp.single_eq_same]
  rfl

/-- `noGoC_toFin` is additive. -/
theorem noGoD_toFin_add (F G : PowerSeries ℚ) :
    noGoC_toFin (F + G) = noGoC_toFin F + noGoC_toFin G := by
  ext e
  rw [map_add, noGoD_coeff_toFin, noGoD_coeff_toFin, noGoD_coeff_toFin, map_add]
  push_cast
  rfl

/-- `½ · noGoC_toFin (2 F) = noGoC_toFin F`. -/
theorem noGoD_half_toFin (F : PowerSeries ℚ) :
    (1 / 2 : ℂ) • noGoC_toFin (2 • F) = noGoC_toFin F := by
  ext e
  rw [MvPowerSeries.coeff_smul, noGoD_coeff_toFin, noGoD_coeff_toFin, map_nsmul, nsmul_eq_mul]
  push_cast
  ring

/-! ### The parts of `F₃` -/

/-- `F₃ = F_pf + F_int`. -/
theorem noGoD_F3_eq : cubAB_F3 = noGoD_Fpf + noGoD_Fint := by
  rw [noGoD_Fint, add_sub_cancel]

/-- `F_pf` has constant term `0`. -/
theorem noGoD_constantCoeff_Fpf : PowerSeries.constantCoeff noGoD_Fpf = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, noGoD_Fpf, PowerSeries.coeff_mk]
  simp

/-- `F_int` has constant term `0`. -/
theorem noGoD_constantCoeff_Fint : PowerSeries.constantCoeff noGoD_Fint = 0 := by
  rw [noGoD_Fint, map_sub, cubAB_constantCoeff_F3, noGoD_constantCoeff_Fpf, sub_zero]

/-- `F₃` in the coupling of `Fin 1` is the squared isotropic series of the Onsager files. -/
theorem noGoD_toFin_F3 : noGoC_toFin cubAB_F3 = onsager_sq onsager_gl_isoFin := by
  rw [noGoD_toFin_eq_ofPS, ← noGoA_ofPS_rename onsager_gl_isoFin, onsager_gl_rename_isoFin,
    noGoA_sq_ofPS, cubAB_F3_eq, PowerSeries.map_expand]

/-- **The decomposition of the isotropic pressure series.**
`ψ = ln 2 - (3/2) log(1 - t²) + ½ TM log det 𝒜 + F_int`: an elementary part, one Onsager-type
term with an integer symbol and multiplier `½`, and the interacting part. -/
theorem noGoD_iso_decomposition :
    onsager_isoPressureSeries =
      MvPowerSeries.C (Real.log 2 : ℂ) -
        (3 / 2 : ℂ) • (PowerSeries.log ℂ).subst
          (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) +
        (1 / 2 : ℂ) • onsager_torusMean (onsager_log noGoD_P) + noGoC_toFin noGoD_Fint := by
  have hF : noGoC_toFin cubAB_F3 = noGoC_toFin noGoD_Fpf + noGoC_toFin noGoD_Fint := by
    rw [← noGoD_toFin_add, ← noGoD_F3_eq]
  rw [noGoA_isoPressure_eq, ← noGoD_toFin_F3, noGoD_torusMean_log, noGoD_half_toFin, hF,
    add_assoc]

end Ising3D
