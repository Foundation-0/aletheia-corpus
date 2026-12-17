/- Reading edition
Combines addition law data with auxiliary ingredients and pointwise estimates to establish
the bounded step in the Mordell tower.
-/

import P.GeometricBounds.U.UniformMarkedHeightReduction
import P.GeometricBounds.T.TowerAndMarkedMassBoundAssembly
import P.GeometricBounds.F.FieldArithmeticInputsFromBoxEstimates
import P.GeometricBounds.A.AuxiliaryParameterEstimateAssembly
import P.GeometricBounds.L.LocalMapModelGrowthAssembly
import P.GeometricBounds.M.MarkedGrowthTowerAssembly

namespace ArithmeticCore.MilnorWood2.StepBounds

theorem grid_extension_and_elimination : MarkedHeightReductionInputs := Scheme2.marked_height_reduction_steps.top (field_arithmetic_inputs additionLawsExistIff (OrderedLevels.grid_extension_and_elimination additionLawsExistIff).discPullback)

theorem jump_iterate_step_bounded : UniformMarkedHeightBound :=
  uniform_marked_height_of_reductions grid_extension_and_elimination LocalModelGrowth2.local_model_growth_steps (fun p => tower_existence p PairedEmbedding.marked_model_growth_to_tower) marked_mass_effectivity_and_rigidity

end ArithmeticCore.MilnorWood2.StepBounds
