/- Reading edition
Combines compatible cone inputs and auxiliary estimates to establish the core slope
hypothesis and deduce the explicit fixed-degree height inequality.
-/

import P.Auxiliary.C.ContinuousPlaceAndConeConstruction
import P.Arithmetic.G.GaussianModelAndFrameSpreadReduction
import P.NumberFields.W.WittReductionKernelAndUniqueness
import P.NumberFields.W.WittLiftOfUnramifiedResidueMap
import P.NumberFields.W.WittHomomorphismCountsFromLifting
import P.NumberFields.C.CompatibleFrobeniusConeReductions
import P.NumberFields.B.BoxEstimateAssembly
import P.NumberFields.C.CoreAuxiliaryEstimatesAndCombinations
import P.NumberFields.F.FrobeniusEstimatesFromCombinationSystems
import P.NumberFields.I.IntegralBasisHouseBounds
import P.NumberFields.D.DoubleTowerAbcInequality
import P.NumberFields.A.AllDegreesFinalAssembly
import P.NumberFields.W.WeightedPresentationFromExtendedInputs
import P.NumberFields.B.BoundedSlopeAndAuxiliaryEstimateAssembly
import P.NumberFields.T.TowerBoundsForExplicitAbcConstants

namespace ArithmeticCore.NumberFields.Bounded2.FixedDegree3
open AuxiliaryTheory Gadget

theorem core_slope_of_bounded_components : ExplicitAbc.LatticeRealizationOfStageHypotheses := fun F _ _ T s m J hyp one hArg =>
  SlopeEstimates.Bounded2.almost_superadditive_of_inputs (exists_compatible_cone_input (G.bounded_plane_model_exists2.elim nonempty_arithmeticModel_of_imported)) SlopeEstimates.Bounded2.bounded_slope_component
    BoxEstimates.combined_bound_of_box_estimate
    (witt_hom_counting_bounds witt_reduction_properties exists_witt_lift_of_unramified) number_field_house_bound bound_of_encoding_properties (combination_to_frobenius_reduction AuxiliaryEstimates.combination_system_existence)
    SlopeEstimates.Bounded2.reductionAxioms_holds SlopeEstimates.Bounded2.frame_slope_reduction_steps F T s m J hyp one (by rwa [SlopeEstimates.Bounded2.numberFieldHeightThreshold, add_comm])

theorem inequality_fixed_degree2 : InequalityFixedDegree2 := fun t F _ _ x h₀ h₁ => by
  have := ExplicitAbc.explicit_abc_of_slope core_slope_of_bounded_components t F x h₀ h₁
  rwa [ExplicitAbc.fieldErrorTerm, add_comm _ (logRootDiscriminant F)] at this

end ArithmeticCore.NumberFields.Bounded2.FixedDegree3
