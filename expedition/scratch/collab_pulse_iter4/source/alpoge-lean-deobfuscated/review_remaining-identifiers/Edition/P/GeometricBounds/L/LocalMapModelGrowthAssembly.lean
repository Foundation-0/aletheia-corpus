/- Reading edition
Combines disk and pullback compatibility, cell decomposition, marked section properties
and Puiseux root parametrization to derive model growth from a local map.
-/

import P.GeometricBounds.M.MeromorphicGermFieldExistence
import P.GeometricBounds.M.MeromorphicGermValuationFacts
import P.GeometricBounds.V.ValuationLogGrowthStep
import P.GeometricBounds.F.FiniteExtensionRamifiedSplit
import P.GeometricBounds.S.SubalgebraAnalyticEvaluation
import P.GeometricBounds.B.BasisChangeDescentStep
import P.GeometricBounds.C.CompleteSectionFamilyBaseChange
import P.GeometricBounds.A.AnalyticModelFromGermIdentities
import P.GeometricBounds.M.MarkedModelBaseChange
import P.GeometricBounds.M.MarkedSectionFamilyCoordinates
import P.GeometricBounds.W.WeightedSectionScalingThreshold
import P.GeometricBounds.I.IntegralModelFromScalingThreshold
import P.GeometricBounds.G.GoodIntegralModelAtUnitScale
import P.GeometricBounds.V.ValuationExponentsAndModelGrowth

namespace ArithmeticCore.MilnorWood2.StepBounds.LocalModelGrowth2

theorem local_model_growth_steps : LocalModelGrowthSteps where
  base_finite := analytic_model_from_germ
  sep_closure := MarkedBaseChange
  galois_action := section_coordinates_from_base_change
  fixed_field := section_scaling_valuation_threshold
  norm_map2 := integral_model_from_scaling_threshold
  trace_map := good_integral_model_at_unit_scale
  model_growth_from_local_map := assemble_local_model_growth

theorem model_growth_from_local_map (hDiscCompat : DiscAndPullbackCompatibility) (cells : Genus2.LaurentFiltrations.CellDecomposition) (hPointEval : PointEvaluationProperties2) (hMarked5 : MarkedSectionAndScalingProperties)
    (hMonicRootFacts : RootMonodromy.monicPolynomialRootFacts) (puiseux_root_parametrization : RootMonodromy.puiseuxRootParametrization) : ModelGrowthFromLocalMap := by
  have hGenusBase := Genus2.LocalModelGrowth.meromorphic_germ_field_exists
  have hBaseProp := Genus2.LocalModelGrowth.meromorphic_germ_dvr_facts
  have hLogGrowth := Genus2.LocalModelGrowth.log_growth_valuation_step hBaseProp
  have hRamifiedSplit := Genus2.LocalModelGrowth.finite_extension_ramified_split hMonicRootFacts puiseux_root_parametrization hBaseProp
  have hAnalyticEval := Genus2.LocalModelGrowth.fg_subalgebra_analytic_eval
  have hCellsSpec := Genus2.LocalModelGrowth.basis_change_descent_step cells
  have hCellsForm := Genus2.LocalModelGrowth.complete_section_family_step cells hRamifiedSplit
  exact local_model_growth_steps.top ⟨hDiscCompat, cells, hPointEval, hMarked5, hGenusBase, hBaseProp, hLogGrowth, hAnalyticEval,
    hCellsSpec, hCellsForm⟩

end ArithmeticCore.MilnorWood2.StepBounds.LocalModelGrowth2
