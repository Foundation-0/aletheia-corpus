/- Reading edition
Uses Zariski density of a parametrizing set of matrices, meaning polynomials vanishing
there are zero, to deduce a specialization statement for the group action on forms.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.U.UniversalFormTransformations
set_option autoImplicit false

namespace ProjectiveVarieties2.D
theorem action_specialization_of_density : GeometricHypotheses → DyadicMatrixPairsDense → genericFamilyParametrization := by
  intro o hAux N c d q
  obtain ⟨t, ψ, a, e, h⟩ := HomogeneousFormTransformations.localAction o.subst o.smooth o.move o.szpiroExport N c d q (genericFamily N d q) fun _ => rfl
  refine ⟨t, ψ, a, ⟨⟨e, fun K _ _ y => ((h K).2 y).1⟩, hAux N q, fun K _ _ O y w g γ m => ?_⟩, fun j => HomogeneousFormTransformations.hom _, fun K _ _ => ⟨(h K).1, fun y => ⟨((h K).2 y).2.1, fun γ => (((h K).2 y).2.2 γ).1⟩⟩⟩
  obtain ⟨u, hu⟩ := HomogeneousFormTransformations.exists_GL_lift_of_dyadic_inverse O w m.1
  obtain ⟨v, hvSpec⟩ := HomogeneousFormTransformations.exists_GL_lift_of_dyadic_inverse O w m.2
  exact (((h K).2 _).2.1 O).2 ((((h K).2 y).2.2 _).2 O u v hu hvSpec ((((h K).2 y).2.1 O).1 g))
end ProjectiveVarieties2.D
