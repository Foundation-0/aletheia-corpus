/- Reading edition
Assembles the core slope hypothesis and derives explicit height bounds involving the
logarithmic radical with double and triple tower constants.
-/

import P.Auxiliary.C.ContinuousPlaceAndConeConstruction
import P.Arithmetic.E.ExistentialWitnessApplicationPart2
import P.NumberFields.W.WittReductionAndSimpleRootLifting
import P.NumberFields.W.WittHomomorphismsAndRamification
import P.NumberFields.C.CountingUnramifiedWittLifts
import P.NumberFields.C.ConeReductionsAndClosedPowers
import P.NumberFields.B.BoxEstimateAssemblyPart3
import P.NumberFields.A.AuxiliaryEstimateAssembly
import P.NumberFields.U.UniformEstimateFromAuxiliaryInput
import P.NumberFields.F.FractionalIdealLatticeApproximation
import P.NumberFields.T.TripleTowerAbcInequalityPart2
import P.NumberFields.D.DoubleTowerAbcInequalityPart2
import P.NumberFields.E.ExplicitAbcTowerBounds
import P.Arithmetic.S.ShiftedExponentialTowerBounds
import P.NumberFields.B.BoundedSlopeComponentAssembly
import P.NumberFields.L.LocalIdealGeneratorsAndMonomialOrder
import P.NumberFields.B.BoundedSlopeProofIngredients

namespace ArithmeticCore.NumberFields.Bounded2
open AuxiliaryTheory

theorem core_slope_hypothesis : ExplicitAbc.LatticeRealizationOfStageHypotheses := fun F _ _ T s m J hyp one hAux =>
  SlopeEstimates.Bounded2.main_of_inputs3 (exists_compatible_cone_input (G.conclusion_of_existence_witness.elim nonempty_arithmeticModel_of_imported))
      SlopeEstimates.Bounded2.bounded_slope_component
    BoxEstimates.combined_bound_of_box_estimate
    (witt_hom_counting_bounds witt_reduction_properties exists_witt_lift_of_unramified) number_field_house_bound bound_of_encoding_properties
        (frobenius_data_of_prime_power_lifts AuxiliaryEstimates.auxiliary_input_of_combined_estimate)
    SlopeEstimates.Bounded2.bounded_slope_input SlopeEstimates.Bounded2.frame_slope_reduction_steps F T s m J hyp one
        (by rwa [SlopeEstimates.Bounded2.numberFieldHeightThreshold, add_comm])

theorem inequality_fixed_degree : InequalityFixedDegree2 := fun t F _ _ x h₀ h₁ => by
  have := ExplicitAbc.explicit_abc_of_slope core_slope_hypothesis t F x h₀ h₁
  rwa [ExplicitAbc.fieldErrorTerm, add_comm _ (logRootDiscriminant F)] at this

theorem double_tower_abc_bound : uniformHeightConductorFamily fun t => StatementData.expTower 2 (2 ^ 16 * (t + 2)) :=
  ExplicitAbc.tower_abc_bound_of_slope core_slope_hypothesis

theorem triple_tower_abc_inequality : TripleTowerAbcInequality := fun t F _ _ x h₀ h₁ => by
  have lin : ∀ a : ℕ, 2 ^ 3 * (a * (t + 2)) ≤ 2 ^ (a * (t + 2)) ∨ a * (t + 2) < 6 := fun a => by
    generalize a * (t + 2) = y
    refine (Nat.lt_or_ge y 6).symm.imp_left fun h => ?_
    induction y, h using Nat.le_induction with
    | base => norm_num
    | succ y h ih => rw [pow_succ 2 y]; omega
  have C : StatementData.expTower 2 (2 ^ 16 * (t + 2)) ≤ StatementData.expTower 3 (2 ^ 13 * (t + 2)) :=
    E.TowerArith.tower_mono6 2 (show _ ≤ 2 ^ (2 ^ 13 * (t + 2)) by have := lin (2 ^ 13); omega)
  have e : 2 ^ (2 ^ 13 * (t + 2)) ≤ StatementData.expTower 2 (2 ^ 11 * (t + 2)) :=
    Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ (2 ^ 11 * (t + 2)) by have := lin (2 ^ 11); omega)
  have := (ExplicitAbc.explicit_abc_of_slope core_slope_hypothesis t F x h₀ h₁).trans (add_le_add le_rfl
    (((ExplicitAbc.imported_projective_level_bound_properties _ F).2.1 _ _ C).trans ((ExplicitAbc.imported_projective_level_bound_properties _ F).2.2.2.1 _ _ e)))
  rwa [ExplicitAbc.fieldErrorTerm, add_comm _ (logRootDiscriminant F)] at this

end ArithmeticCore.NumberFields.Bounded2
