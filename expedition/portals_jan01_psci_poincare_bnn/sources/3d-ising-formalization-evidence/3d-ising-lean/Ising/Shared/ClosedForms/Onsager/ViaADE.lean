import Ising.Shared.ClosedForms.Onsager.Bridge
import Ising.Shared.ClosedForms.Onsager.Closure
import Ising.Shared.ClosedForms.Onsager.ToADE
import Ising.Shared.Consequences.DifferentialEquations.BivariateObstruction
import Ising.Shared.ClosedForms.Onsager.GlueType

/-!
# No Onsager-type formula: the route through the two-variable theorem

Suppose the three-coupling pressure series `ψ(t_0, t_1, t_2)` were of Onsager type. Identifying
the two transverse couplings (`t_2 ↦ t_1`, `onsager_type_subst`) and removing the elementary
part `ln 2 - ½ ln(1 - t_0²) - ln(1 - t_1²)` (`onsager_type_add_log`, `onsager_type_add_C`)
leaves `F(t_0², t_1²)` of Onsager type, where `F = equalTransverse`. The bridge gives a linear
equation for it, the squaring transfer one for `F`, and `F` would satisfy an algebraic
differential equation, contradicting `equalTransverse_no_ADE`.
-/

namespace Ising3D

/-- **Route via `equalTransverse_no_ADE`.** The high-temperature expansion of the pressure of
the anisotropic Ising model on `ℤ³` is not of Onsager type. -/
theorem onsager_notType_viaADE : ¬ OnsagerType onsager_pressureSeries := by
  intro h
  have h1 := onsager_gl_type_reduce (![0, 1, 1] : Fin 3 → Fin 2) (fun _ ↦ 1)
    (onsager_type_subst _ _ h)
  have h2 : OnsagerType (onsager_sq (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) := by
    rw [onsager_gl_sq_equalTransverse]
    simpa using h1
  exact equalTransverse_no_ADE (onsager_satisfiesADE₂_of_eulerAnnihilated
    (onsager_eulerAnnihilated_of_sq (onsager_eulerAnnihilated_of_type (by norm_num) h2)))

end Ising3D
