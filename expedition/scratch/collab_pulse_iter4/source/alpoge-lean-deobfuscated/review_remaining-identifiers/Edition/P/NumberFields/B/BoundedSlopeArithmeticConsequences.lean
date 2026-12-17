/- Reading edition
Combines bounded slope estimates to obtain explicit abc inequalities, binary form radical
bounds, nonvanishing estimates, and effective height bounds for curves and periods.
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
import P.NumberFields.T.TripleTowerAbcInequality
import P.NumberFields.D.DoubleTowerAbcInequality
import P.NumberFields.E.ExplicitHeightBoundsFromSlope
import P.NumberFields.A.AllDegreesFinalAssembly
import P.NumberFields.W.WeightedPresentationFromExtendedInputs
import P.NumberFields.B.BoundedSlopeAndAuxiliaryEstimateAssembly

namespace ArithmeticCore.NumberFields.Bounded2
open AuxiliaryTheory Gadget

theorem core_slope_of_bounded_components : ExplicitAbc.LatticeRealizationOfStageHypotheses := fun F _ _ T s m J hyp one hArg =>
  SlopeEstimates.Bounded2.almost_superadditive_of_inputs (exists_compatible_cone_input (G.bounded_plane_model_exists2.elim nonempty_arithmeticModel_of_imported)) SlopeEstimates.Bounded2.bounded_slope_component
    BoxEstimates.combined_bound_of_box_estimate
    (witt_hom_counting_bounds witt_reduction_properties exists_witt_lift_of_unramified) number_field_house_bound bound_of_encoding_properties (combination_to_frobenius_reduction AuxiliaryEstimates.combination_system_existence)
    SlopeEstimates.Bounded2.reductionAxioms_holds SlopeEstimates.Bounded2.frame_slope_reduction_steps F T s m J hyp one (by rwa [SlopeEstimates.Bounded2.numberFieldHeightThreshold, add_comm])

theorem inequality_fixed_degree : InequalityFixedDegree2 := fun t F _ _ x h₀ h₁ => by
  have := ExplicitAbc.explicit_abc_of_slope core_slope_of_bounded_components t F x h₀ h₁
  rwa [ExplicitAbc.fieldErrorTerm, add_comm _ (logRootDiscriminant F)] at this

theorem double_tower_abc_bound : uniformHeightConductorFamily fun t => StatementData.expTower 2 (2 ^ 16 * (t + 2)) := ExplicitAbc.tower_abc_bound_of_slope core_slope_of_bounded_components

theorem triple_tower_abc_inequality : TripleTowerAbcInequality := fun t F _ _ x h₀ h₁ => by
  have lin : ∀ a : ℕ, 2 ^ 3 * (a * (t + 2)) ≤ 2 ^ (a * (t + 2)) ∨ a * (t + 2) < 6 := fun a => by
    generalize a * (t + 2) = y
    refine (Nat.lt_or_ge y 6).symm.imp_left fun h => ?_
    induction y, h using Nat.le_induction with
    | base => norm_num
    | succ y h ih => rw [pow_succ 2 y]; omega
  have C : StatementData.expTower 2 (2 ^ 16 * (t + 2)) ≤ StatementData.expTower 3 (2 ^ 13 * (t + 2)) :=
    E.TowerArith.tower_mono10 2 (show _ ≤ 2 ^ (2 ^ 13 * (t + 2)) by have := lin (2 ^ 13); omega)
  have e : 2 ^ (2 ^ 13 * (t + 2)) ≤ StatementData.expTower 2 (2 ^ 11 * (t + 2)) :=
    Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ (2 ^ 11 * (t + 2)) by have := lin (2 ^ 11); omega)
  have := (ExplicitAbc.explicit_abc_of_slope core_slope_of_bounded_components t F x h₀ h₁).trans (add_le_add le_rfl
    (((ExplicitAbc.imported_projective_level_bound_properties _ F).2.1 _ _ C).trans ((ExplicitAbc.imported_projective_level_bound_properties _ F).2.2.2.1 _ _ e)))
  rwa [ExplicitAbc.fieldErrorTerm, add_comm _ (logRootDiscriminant F)] at this

theorem binary_form_bound_of_witt_vanishing {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    ExplicitAbc.binaryFormRadicalBound q (1 / (t + 1)) (ExplicitAbc.projectiveExponent (ExplicitAbc.certificateLevel2 q t)) (ExplicitAbc.binaryFormRadicalBoundParameter q t) :=
  ExplicitAbc.explicit_bound_of_three_le core_slope_of_bounded_components hq t

theorem nonzero_vanishing_bound : nonzeroVanishingBound vanishingBoundParameter := nonzero_vanishing_bound_of_slope core_slope_of_bounded_components

theorem uniform_curve_height_bound : uniformCurveHeightBound curveHeightParameter := uniform_curve_height_of_slope core_slope_of_bounded_components

theorem plane_point_height_bound : planePointHeightBound planePointHeightParameter := plane_point_height_of_slope core_slope_of_bounded_components

theorem ackermann_effective_height_bounds : Constants2.ExplicitInequalities2.EffectiveHeightBounds2 fun g => ack 12 (g + 5) := ackermann_height_bounds_of_slope core_slope_of_bounded_components

theorem uniform_pair_estimate : polylogSpecializationBound := uniform_pair_estimate_of_slope core_slope_of_bounded_components

end ArithmeticCore.NumberFields.Bounded2
