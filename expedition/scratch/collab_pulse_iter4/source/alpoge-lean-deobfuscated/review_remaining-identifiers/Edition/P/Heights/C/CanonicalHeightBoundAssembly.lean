/- Reading edition
Combine the inputs on dual abelian varieties, base change,
semistable counts, theta levels and torsion. Derive the height gap
and subgroup estimates, then prove finiteness at bounded height.
-/

import P.Heights.C.CanonicalHeightsInputAssembly
import P.AdditionalResults.C.CanonicalHeightAssemblyWithNormalization
import P.AdditionalResults.A.AbelianHeightDataAndDifferential
import P.AdditionalResults.R.RankSelectionFromNumberFieldCounts
import P.AdditionalResults.E.ExplicitWeightedTangentHeightBounds
import P.AdditionalResults.A.AbelianEnumerationCorollaryTransfer
import P.AdditionalResults.U.UniformBoundForScaledCoordinatePowers
import P.AdditionalResults.A.AbelianVarietyBoundAssembly
import P.Arithmetic.S.SemistableValuationAndCountingInputs
import P.AbelianHeights.A.AbelianVarietyBaseChange
set_option autoImplicit false

namespace CanonicalHeights2.Poly
open ArithmeticCore.Effective.DualAssembly

theorem level2 : P.TopFormTransfer.HasEffectiveThetaLevels := ⟨(importedProjectiveLevelBound · 0), _, _, squared_level_factor_estimate, fun g => ⟨projectiveLevelBound_pos g 0,
  (((by decide : Even 8).mul_right _).mul_right _), Dvd.intro_left _ rfl,
  (Nat.add_le_add_right (Nat.le_add_left _ _) 1).trans (projective_height_error_le_ack g 0 0)⟩⟩

theorem polynomial_input : ImportedInputs where
  dualInput := ArithmeticCore.AbelianHeights2.Dual.term_model_algebraic
  dualPointsConsequence := dual_points_consequence
  dualPointsInput := dual_points_input
  dual_foundation2 := ArithmeticCore.Effective.DualAssembly.dual_reduction_assembly
  dualFoundationTriple := dual_foundation_triple
  dualPointsReductionBound := dual_points_reduction_bound
  dualStepConsequence := dual_step_consequence
  hDual5 := dual_final_assembly
  dualShear := ArithmeticCore.AbelianHeights2.Dual.period_lattice_symplectic_frame
  shearForward2 := ArithmeticCore.AbelianHeights2.Dual.additiveCorrection
  dualAuxiliaryReduction := dual_auxiliary_reduction
  dualHeightJump := dual_height_jump
  dualHeightInput := ArithmeticCore.AbelianHeights2.Dual.balanced_uniformization_exists
  neronSpec := ArithmeticCore.AbelianHeights2.Neron2.abelian_baseChange_exists
  dualSpec := dual_spec_holds
  semistableInput := ArithmeticCore.Effective.SemistableCounting.semistable_counting_estimates
  hThird4 := TorsionPoints2.integral_adjoints_and_trace_nondegeneracy
  sharedConsequence := TorsionPoints2.kernel_bound_transfer
  hJoint7 := TorsionPoints2.reduced_form_generator_bound
  relationConsequence := TorsionPoints2.minimal_subspace_span_bound
  base_input3 := TorsionPoints2.numerical_bounds
  commonSharedConsequence := TorsionPoints2.siegel_projection
  rescaledSupportFiber := level2
  heightCondition := CanonicalHeights2.P.height_condition_of_normalization DynamicalHeightDescent.cellsFromWires height_eq_log_height_div_degree number_field_height_properties hermitian_form_of_positive_quadratic nat_mod_reduction_input height_le_canonical_add_const

theorem importedLangSilvermanProof : ImportedLangSilverman := point_bound_of_sublevel_bound (preliminary_hypotheses polynomial_input TorsionPoints2.twoVarietyResultProof)
theorem auxiliary_polynomial_bound : heightBound_of_small_generators := sublevel_bound_of_hypotheses (preliminary_hypotheses polynomial_input TorsionPoints2.twoVarietyResultProof)
theorem importedHeightGapProof : HeightGapAndSubgroupCount := height_gap_and_subgroup_count (preliminary_hypotheses polynomial_input TorsionPoints2.twoVarietyResultProof)
theorem additional_polynomial_bound : regulatorBounds := independent_family_bounds (preliminary_hypotheses polynomial_input TorsionPoints2.twoVarietyResultProof)
theorem cmFieldPropertiesProof : CMFieldProperties2 := ⟨fun K _ A m c P => ⟨(exists_witness_above_cubic_threshold (preliminary_hypotheses polynomial_input TorsionPoints2.twoVarietyResultProof) K A m c).1 P,
  (exists_witness_above_cubic_threshold (preliminary_hypotheses polynomial_input TorsionPoints2.twoVarietyResultProof) K A m c).2.2 P⟩, P.vertexAtPlace ArithmeticCore.AbelianHeights2.theta_height_discriminant_bound importedAllVarietiesOccurInFamilies⟩
theorem polynomial_companion_statement : BoundedHeightFiniteness2 :=
  P.selectByRank NumberFieldHeights4.cmFieldPropertiesProof ⟨_, ((NumberFieldHeights4.integral_thue_of_pipeline.2 _ _).1 PolynomialHeightBounds.polynomial_weighted_tangent_bound).2.2.1⟩

end CanonicalHeights2.Poly
