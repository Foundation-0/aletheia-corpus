import Ising.Shared.MagneticField.General.Coefficients
import Ising.Shared.DifferentialEquations.Linear.GenDegCriterion
import Ising.Shared.ClosedForms.Criteria.ClosedFormNoGo
import Ising.Shared.ClosedForms.Onsager.Main
import Ising.Shared.Pressure.Convergence.MainConditional

/-!
# The general no-go theorem for closed forms of Onsager type

The nearest-neighbour Ising model on `ℤ³` has four parameters: the couplings `K_0, K_1, K_2` and
the field `h`. `ising3D_general_nogo` collects, case by case, what is proved about closed forms
of Onsager type (`OnsagerType`) for its pressure:

1. three couplings and a field (low temperature or high field): none
   (`genFld_not_onsagerType`);
2. three couplings, zero field (high temperature): none (`isingPressure_not_onsagerType`);
3. two couplings, zero field: none at high temperature and none at low temperature;
4. one coupling and a field: none (`isoFld_not_onsagerType`);
5. one coupling, zero field, the isotropic model alone: a closed form of Onsager type would make
   the series `p` D-finite, and then the pressure has a rational local expansion at the critical
   point, every power-law exponent of its singular part there is rational, and the critical
   point `t_c` is algebraic if the high-temperature branch is singular there.

Case 5 is the only one not excluded. It would follow from a proof that `p` is not D-finite,
which is open, and `ising3D_iso_no_onsager_of_irrational_exponent` states the resulting
criterion: an irrational exponent at the critical point excludes it as well. No
argument that uses only the structure of droplets can decide case 5, because the square-lattice
model has the same structure and has Onsager's closed form at zero field.
-/

open Filter Topology

namespace Ising3D

/-- **Three couplings and a field.** The formal reduced pressure of the general model is not of
Onsager type in the variables `(e^{-2h}, e^{-4K_0}, e^{-4K_1}, e^{-4K_2})`. -/
theorem genFld_not_onsagerType :
    ¬ OnsagerType (MvPowerSeries.map (algebraMap ℚ ℂ) genFld_freeEnergy) := fun h ↦
  isoFld_not_onsagerType (by
    rw [← genFld_subst_diag]
    exact onsager_type_subst (![0, 1, 1, 1] : Fin 4 → Fin 2) (fun _ ↦ 1) h)

/-- **An Onsager-type formula for the isotropic zero-field model has rational exponents.** If the
isotropic zero-field pressure series is of Onsager type, then `p` is D-finite, the reduced
pressure has a rational local expansion at `t_c`, every exponent `θ` of a singular part
`A (t_c - t)^θ` is rational, and `t_c` is algebraic if the high-temperature branch is singular at
`t_c`. -/
theorem ising3D_iso_onsager_consequences (h : OnsagerType onsager_isoPressureSeries) :
    IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) ∧
      HasRationalLocalExpansion reducedPressure criticalT ∧
      (∀ (g : ℝ → ℝ) (A θ : ℝ), AnalyticAt ℝ g criticalT → A ≠ 0 →
        Tendsto (fun t : ℝ ↦ (reducedPressure t - g t) / (criticalT - t) ^ θ)
          (𝓝[<] criticalT) (𝓝 A) → ∃ r : ℚ, (r : ℝ) = θ) ∧
      (HSingL → IsAlgebraic ℚ criticalT) :=
  ⟨onsager_isDFinite_of_isoType h,
    isDFinite_isotropicSeries_consequences (onsager_isDFinite_of_isoType h)⟩

/-- **An irrational critical exponent excludes the last case.** If, to the left of `t_c`, the
reduced pressure minus a function analytic at `t_c` behaves like `A (t_c - t)^θ` with `A ≠ 0`
and `θ` irrational, then the isotropic zero-field pressure series is not of Onsager type. -/
theorem ising3D_iso_no_onsager_of_irrational_exponent (g : ℝ → ℝ) (A θ : ℝ)
    (hg : AnalyticAt ℝ g criticalT) (hA : A ≠ 0) (hθ : Irrational θ)
    (hlim : Tendsto (fun t : ℝ ↦ (reducedPressure t - g t) / (criticalT - t) ^ θ)
      (𝓝[<] criticalT) (𝓝 A)) :
    ¬ OnsagerType onsager_isoPressureSeries := fun h ↦
  isotropicSeries_not_isDFinite_of_irrational_exponent g A θ hg hA hθ hlim
    (onsager_isDFinite_of_isoType h)

/-- **The general no-go theorem.** The pressure of the nearest-neighbour Ising model on `ℤ³` has
no closed form of Onsager type as a function of three couplings and a field, of three couplings,
of two couplings (at high or at low temperature), or of one coupling and a field. For the
isotropic zero-field model alone such a closed form forces `p` to be D-finite, with rational
exponents at the critical point and an algebraic critical point if the high-temperature branch
is singular there. -/
theorem ising3D_general_nogo :
    ¬ OnsagerType (MvPowerSeries.map (algebraMap ℚ ℂ) genFld_freeEnergy) ∧
      ¬ OnsagerType onsager_pressureSeries ∧
      ¬ OnsagerType (MvPowerSeries.subst
        (fun j ↦ (MvPowerSeries.X (![0, 1, 1] j) : MvPowerSeries (Fin 2) ℂ))
        onsager_pressureSeries) ∧
      ¬ OnsagerType (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) ∧
      ¬ OnsagerType (MvPowerSeries.map (algebraMap ℚ ℂ) isoFld_freeEnergy) ∧
      (OnsagerType onsager_isoPressureSeries →
        IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) ∧
          HasRationalLocalExpansion reducedPressure criticalT ∧
          (∀ (g : ℝ → ℝ) (A θ : ℝ), AnalyticAt ℝ g criticalT → A ≠ 0 →
            Tendsto (fun t : ℝ ↦ (reducedPressure t - g t) / (criticalT - t) ^ θ)
              (𝓝[<] criticalT) (𝓝 A) → ∃ r : ℚ, (r : ℝ) = θ) ∧
          (HSingL → IsAlgebraic ℚ criticalT)) :=
  ⟨genFld_not_onsagerType, isingPressure_not_onsagerType, isingPressure_not_onsagerType_plane,
    lowT_not_onsagerType, isoFld_not_onsagerType, ising3D_iso_onsager_consequences⟩

end Ising3D
