/- Reading edition
Uses point evaluation properties and auxiliary tower assumptions to assemble the tower
construction and the marked mass effectivity and rigidity theorem.
-/

import P.GeometricBounds.A.ArithmeticInputsForTowerAndMassBounds
import P.GeometricBounds.A.AuxiliaryEstimatesAssembly
import P.GeometricBounds.M.MarkedMassEstimateIngredients
import P.GeometricBounds.G.GenusTowerAssembly

namespace ArithmeticCore.MilnorWood2.StepBounds

theorem tower_existence (p : PointEvaluationProperties2) (t : MarkedModelGrowthToTower) : TowerFromMarkedModelGrowth :=
  AuxiliaryEstimates6.presentation_tower_steps.top additionLawsExistIff (OrderedLevels.grid_extension_and_elimination additionLawsExistIff).discPullback
    (AuxiliaryEstimates6.assemble_field_arithmetic_inputs LaurentBasics.plane_model_presentation_steps Genus2.genus_ingredients Genus2.LaurentFiltrations.gradedFamily.hBoxAux4 p) t

theorem marked_mass_effectivity_and_rigidity (p : PointEvaluationProperties2) : MarkedMassEffectivityAndRigidity :=
  Size2.marked_mass_reduction_steps.top additionLawsExistIff (Size2.assemble_field_arithmetic_inputs FiltrationDifferentials.differential_metric_steps additionLawsExistIff independent_differential_extension Genus2.genus_ingredients Genus2.LaurentFiltrations.gradedFamily.hBoxAux4 p)

end ArithmeticCore.MilnorWood2.StepBounds
