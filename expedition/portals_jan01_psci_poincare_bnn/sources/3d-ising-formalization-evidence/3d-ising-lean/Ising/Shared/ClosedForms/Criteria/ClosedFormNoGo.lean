import Ising.Shared.MagneticField.Isotropic.Slice
import Ising.Shared.MagneticField.Planar.Slice
import Ising.Shared.ClosedForms.Onsager.Strong
import Ising.Shared.ClosedForms.Onsager.Isotropic

/-!
# Closed forms of Onsager type for the three-dimensional Ising model: summary

The isotropic zero-field model has one parameter, the coupling `K`. It sits inside three
two-parameter families, and in none of them does the pressure have a closed form of Onsager type
(`OnsagerType`, `OnsagerDefs.lean`):

1. two couplings at high temperature, `K₂ = K₃`, in the variables `tanh K_d`
   (`isingPressure_not_onsagerType_plane`);
2. two couplings at low temperature, `K_y = K_z`, in the variables `e^{-4K_x}`, `e^{-4K_⊥}`
   (`lowT_not_onsagerType`);
3. one coupling and a magnetic field, in the variables `e^{-2h}`, `e^{-4K}`
   (`isoFld_not_onsagerType`).

So no formula of Onsager type for the isotropic zero-field pressure extends to unequal couplings
or to a nonzero field. For the one-variable isotropic zero-field series itself, a formula of
Onsager type would make the series `p` D-finite (`onsager_isDFinite_of_isoType`); whether `p` is
D-finite is open, so this last case is not decided here.

The second theorem records the role of the field value: at every field value `e^{-2h} = μ₀`
transcendental over `ℚ`, the reduced pressure as a series in `e^{-4K}` satisfies no algebraic
differential equation, in dimension three and in dimension two. In dimension two the closed
forms of Onsager (`μ₀ = 1`) and of Lee and Yang (`μ₀ = -1`) are at algebraic values.
-/

namespace Ising3D

/-- **No closed form of Onsager type in any two-parameter family through the isotropic
zero-field model**, and the reduction of the remaining one-parameter case to D-finiteness. -/
theorem ising_onsagerType_nogo :
    ¬ OnsagerType (MvPowerSeries.subst
        (fun j ↦ (MvPowerSeries.X (![0, 1, 1] j) : MvPowerSeries (Fin 2) ℂ))
        onsager_pressureSeries) ∧
      ¬ OnsagerType (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) ∧
      ¬ OnsagerType (MvPowerSeries.map (algebraMap ℚ ℂ) isoFld_freeEnergy) ∧
      (OnsagerType onsager_isoPressureSeries →
        IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)) :=
  ⟨isingPressure_not_onsagerType_plane, lowT_not_onsagerType, isoFld_not_onsagerType,
    onsager_isDFinite_of_isoType⟩

/-- **Generic field values.** For every `μ₀ ∈ ℂ` transcendental over `ℚ`, the reduced pressure
at the field value `e^{-2h} = μ₀`, as a series in `w = e^{-4K}`, satisfies no algebraic
differential equation over `ℂ(w)`: for the isotropic model on `ℤ³`, and for the square
lattice. -/
theorem ising_field_slice_nogo (μ₀ : ℂ) (hμ : Transcendental ℚ μ₀) :
    ¬ SatisfiesADE (isoFld_slice μ₀) ∧ ¬ SatisfiesADE (planeFld_slice μ₀) :=
  ⟨isoFld_slice_not_ADE μ₀ hμ, planeFld_slice_not_ADE μ₀ hμ⟩

end Ising3D
