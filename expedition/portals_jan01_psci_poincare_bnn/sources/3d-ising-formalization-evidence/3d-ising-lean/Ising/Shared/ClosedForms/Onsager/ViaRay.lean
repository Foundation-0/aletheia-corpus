import Ising.Shared.ClosedForms.Onsager.Bridge
import Ising.Shared.ClosedForms.Onsager.Closure
import Ising.Shared.ClosedForms.Onsager.ToADE
import Ising.Shared.Consequences.DifferentialEquations.RayNoADE
import Ising.Shared.ClosedForms.Onsager.GlueType

/-!
# No Onsager-type formula: the route through a transcendental ray

Suppose the three-coupling pressure series were of Onsager type. Restricting to the ray
`t_1 = t_2 = c t_0` with `c` transcendental (`onsager_type_subst`) and removing the elementary
part leaves `G(t²)` of Onsager type in one variable, where `G = raySeries (c²)`. The bridge and
the squaring transfer give a linear differential equation for `G`, hence an algebraic
differential equation, contradicting `raySeries_no_ADE` (`c²` is transcendental).
-/

namespace Ising3D

/-- **Route via `raySeries_no_ADE`.** The high-temperature expansion of the pressure of the
anisotropic Ising model on `ℤ³` is not of Onsager type. -/
theorem onsager_notType_viaRay : ¬ OnsagerType onsager_pressureSeries := by
  intro h
  obtain ⟨c, hc⟩ := onsager_gl_exists_transcendental_sq
  have h1 := onsager_gl_type_reduce (fun _ : Fin 3 ↦ (0 : Fin 1)) ![1, c, c]
    (onsager_type_subst _ _ h)
  have h2 : OnsagerType (onsager_sq (onsager_gl_rayFin (c ^ 2))) := by
    rw [onsager_gl_sq_rayFin]
    exact h1
  have h3 := onsager_satisfiesADE_of_eulerAnnihilated
    (onsager_eulerAnnihilated_of_sq (onsager_eulerAnnihilated_of_type (by norm_num) h2))
  rw [onsager_gl_rename_rayFin] at h3
  exact raySeries_no_ADE (c ^ 2) hc h3

end Ising3D
