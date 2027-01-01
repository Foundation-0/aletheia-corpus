import Ising.Shared.ClosedForms.Onsager.Bridge
import Ising.Shared.ClosedForms.Onsager.Closure
import Ising.Shared.ClosedForms.Onsager.ToADE
import Ising.Shared.ClosedForms.Onsager.GlueType

/-!
# The isotropic model: an Onsager-type formula would make `p` D-finite

Restricting the pressure series to the diagonal `t_0 = t_1 = t_2 = t` gives the isotropic
series `ψ(t) = ln 2 - (3/2) ln(1 - t²) + p(t²)`. If it were of Onsager type, the bridge and the
squaring transfer would make `p` D-finite. Whether `p` is D-finite is open (the proposition
`IsotropicSeriesNotDFinite` of the root file); this file records the implication.
-/

namespace Ising3D

/-- The high-temperature expansion of the isotropic pressure in `t = tanh K`. -/
noncomputable def onsager_isoPressureSeries : MvPowerSeries (Fin 1) ℂ :=
  MvPowerSeries.subst (fun _ : Fin 3 ↦ (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ))
    onsager_pressureSeries

/-- **Isotropic Onsager-type formulas force D-finiteness.** If the isotropic pressure series is
of Onsager type, then the reduced pressure series `p` is D-finite. -/
theorem onsager_isDFinite_of_isoType (h : OnsagerType onsager_isoPressureSeries) :
    IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) := by
  have h0 : OnsagerType (MvPowerSeries.subst (fun j : Fin 3 ↦ (fun _ ↦ (1 : ℂ)) j •
      (MvPowerSeries.X ((fun _ ↦ (0 : Fin 1)) j) : MvPowerSeries (Fin 1) ℂ))
      onsager_pressureSeries) := by
    simpa [onsager_isoPressureSeries] using h
  have h1 := onsager_gl_type_reduce _ _ h0
  have h2 : OnsagerType (onsager_sq onsager_gl_isoFin) := by
    rw [onsager_gl_sq_isoFin]
    simpa using h1
  have h3 := onsager_isDFinite_of_eulerAnnihilated
    (onsager_eulerAnnihilated_of_sq (onsager_eulerAnnihilated_of_type (by norm_num) h2))
  rwa [onsager_gl_rename_isoFin] at h3

end Ising3D
