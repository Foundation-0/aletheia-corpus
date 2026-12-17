/- Reading edition
Derives auxiliary system bounds from addition law and cone inputs, then combines two
estimates to obtain the cone comparison bound.
-/

import P.GeometricBounds.G.GenusTowerAssembly
import P.GeometricBounds.M.ModelGrowthFromLocalMapMain
import P.GeometricBounds.A.AuxiliaryEstimatesAssemblyPart2
import P.GeometricBounds.A.AuxiliaryParameterEstimatesBundlePart2
import P.GeometricBounds.W.WeightedFormAndSystemBoundAssembly
import P.GeometricBounds.F.FinitePlaceFactsForNumberFields

namespace ArithmeticCore.MilnorWood2.Genus2
open Cone

theorem grid_extension_and_elimination : MarkedHeightReductionInputs := Scheme2.point_height_reduction_steps.top additionLawsExistIff (OrderedLevels.grid_extension_and_elimination additionLawsExistIff).discPullback ArithmeticModel.finite_place_facts LaurentFiltrations.gradedFamily

theorem weighted_form_representations : ForAllMarkedSystems System.HasWeightedFormRepresentation :=
  grid_extension_and_elimination.2.2.1 additionLawsExistIff (OrderedLevels.grid_extension_and_elimination additionLawsExistIff).discPullback LaurentFiltrations.gradedFamily grid_extension_and_elimination.1 finite_type_valuation_data
    (LocalModelGrowth.model_growth_from_local_map (OrderedLevels.grid_extension_and_elimination additionLawsExistIff).discPullback LaurentFiltrations.gradedFamily RootMonodromy.root_monodromy_steps.hCells RootMonodromy.puiseux_root_parametrization) tower_existence
    marked_mass_effectivity_and_rigidity

theorem forms2 : ForAllMarkedSystems System.Approximation3 := fun g S Q co cell pos h =>
  system_bound_from_weighted_forms Q (grid_extension_and_elimination.1 g S Q co cell pos h) (weighted_form_representations g S Q co cell pos h)

end ArithmeticCore.MilnorWood2.Genus2
