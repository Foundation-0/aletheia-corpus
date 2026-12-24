/- Reading edition
Combines valuation coordinate and field transfer hypotheses to establish general type
specialization for presentations satisfying a distinguished variable degree bound.
-/

import P.UniformPoints.E.EffectivePointBoundStatements
import P.UniformPoints.G.GeneralTypeUnderParameterSpecialization
set_option autoImplicit false
namespace UniformPoints2.GeneralTypeSpecializationAndCovers.Y
open MvPolynomial Set IntermediateField GT UniformBounds2
theorem general_type_specialization_of_inputs (coordWeight : UniformBounds2.ValuationExtensionExistence) (dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (down2 : UniformBounds2.GeneralTypeDescends) (hBasisSpecialization : UniformBounds2.GeneralTypeBasisSpecialization) : UniformPoints2.Y.GeneralTypeFromSpecialization := by
  intro k F L _ _ _ _ _ _ _ _ F' L' π σ _ _ _ _ _ _ R η p w w' hEtaGen hpGen le hwGen hwPrimeGen hIndexCondition hAlgIndep hProductCondition hRelations6 hRankCondition hd gt
  letI : Algebra k L' := ((algebraMap F' L').comp (algebraMap k F')).toAlgebra
  haveI : IsScalarTower k F' L' := .of_algebraMap_eq fun _ => rfl
  have h0 : ∀ P : MvPolynomial π k, aeval η P = 0 → aeval p P = 0 := fun P e => RingHom.mem_ker.1 (le (RingHom.mem_ker.2 e))
  obtain ⟨Y, hY⟩ := ValuationSpecialization.right_independent_of_basis_change p hpGen
  by_cases e : ∀ P : MvPolynomial π k, aeval p P = 0 → aeval η P = 0
  · exact general_type_of_same_relations sub down2 hpGen h0 hwGen hwPrimeGen hIndexCondition hAlgIndep hProductCondition hRelations6 hRankCondition hd gt hY e
  · push_neg at e
    exact general_type_of_strict_specialization coordWeight dvr_of_transcendence_center sub down2 hBasisSpecialization hEtaGen hpGen h0 hwGen hwPrimeGen hIndexCondition hAlgIndep hProductCondition hRelations6 hRankCondition hd gt hY e
end UniformPoints2.GeneralTypeSpecializationAndCovers.Y
