/- Reading edition
Uses density of matrix parameter sets to show the linear group action on multihomogeneous
forms is given by polynomial coefficient formulas with a scalar factor.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.U.UniversalFormTransformations
import P.Varieties.C.CoefficientSpecializationAndReduction
set_option autoImplicit false

namespace ProjectiveVarieties2.D
attribute [local irreducible] multiDegreeSupport ofCoeffs2 linearSubst4 in
theorem polynomial_action_of_density : CoreHypotheses → DyadicMatrixPairsDense → formFamilyParametrization := by
  intro o hParam s N c d
  obtain ⟨t, ψ, k⟩ := CoefficientSpecialization.elim o.linearSubst4 o.elimination2 s N c d
  obtain ⟨a, e, h⟩ := HomogeneousFormTransformations.fullBoxFactor o.linearSubst4 o.components3 o.smooth o.move o.leftInput s N c d
  refine ⟨t, ψ, a, ⟨⟨e, fun K _ _ y => (h K y).1⟩, hParam N 1, fun K _ _ O y w g γ m => ?_⟩, fun K _ _ y => ⟨fun O => (k K O y).symm, fun γ => ((h K y).2 γ).1⟩⟩
  obtain ⟨u, hu⟩ := HomogeneousFormTransformations.exists_GL_lift_of_dyadic_inverse O w m.1
  obtain ⟨v, hvSpec⟩ := HomogeneousFormTransformations.exists_GL_lift_of_dyadic_inverse O w m.2
  exact (k K O _).1 (((h K y).2 _).2 O u v hu hvSpec ((k K O y).2 g))
end ProjectiveVarieties2.D
