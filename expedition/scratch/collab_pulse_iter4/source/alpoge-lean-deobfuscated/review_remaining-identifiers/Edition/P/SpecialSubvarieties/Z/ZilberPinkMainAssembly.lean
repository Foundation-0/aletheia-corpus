/- Reading edition
Assembles imported analytic, arithmetic and Lie theoretic inputs into tower growth,
uniform theta bounds, distance bundles at levels six to nine, and the final counting and
effective bounds.
-/

import P.SpecialSubvarieties.B.BundledAxiomProjections
import P.SpecialSubvarieties.E.ExplicitCoordinateBoundsAssembly
import P.SpecialSubvarieties.G.GrowthFunctionAndTowerAssembly
import P.SpecialSubvarieties.D.DiscriminantBoundInstances
import P.SpecialSubvarieties.S.SizeBoundFromDimensionFormula
import P.SpecialSubvarieties.O.OptimalCountingByCoordinateSlicing
import P.SpecialSubvarieties.V.ValuationCompatibleSpecializationLift
import P.SpecialSubvarieties.L.LieSizeFromCombinedHypotheses
import P.SpecialSubvarieties.E.ExtensionDegreeBoundAssembly
import P.MixedShimura.E.EffectiveZilberPinkBothCases
import P.MixedShimura.E.ExplicitTowerPolynomialBounds

set_option autoImplicit false

namespace ZilberPink3.J
open Siegel2 BundledAxiomProjections

theorem towerGrowthStatement_holds : G.TowerGrowthStatement :=
  G.towerGrowthStatement_proof (ZilberPinkAssembly3.coeff_norm_holds ⟨⟩) (ZilberPinkAssembly3.prelim_auxiliary_hypothesis ⟨⟩) (ZilberPinkAssembly3.lambda_bounds_hold ⟨⟩) (ZilberPinkAssembly3.analytic_uniformization_step ⟨⟩)
    (ZilberPinkAssembly3.torsion_values_of_inputs ⟨⟩) (ZilberPinkAssembly3.uniformization_core_estimate ⟨⟩) (ZilberPinkAssembly3.uniformization_final_estimate ⟨⟩) (ZilberPinkAssembly3.frobenius_degree_input ⟨⟩)

theorem uniformThetaBounds_holds : UniformThetaBoundsAndRelations :=
  G.uniformThetaBounds_proof (ZilberPinkAssembly3.coeff_norm_holds ⟨⟩) (ZilberPinkAssembly3.prelim_auxiliary_hypothesis ⟨⟩) (ZilberPinkAssembly3.lambda_bounds_hold ⟨⟩) (ZilberPinkAssembly3.analytic_uniformization_step ⟨⟩)
    (ZilberPinkAssembly3.torsion_values_of_inputs ⟨⟩) (ZilberPinkAssembly3.uniformization_core_estimate ⟨⟩) (ZilberPinkAssembly3.uniformization_final_estimate ⟨⟩) (ZilberPinkAssembly3.frobenius_degree_input ⟨⟩) (GrowthBounds.J.mem_admissible_iff)
    (ThetaAndLieBounds.tower_bound_from_frame GrowthBounds.J.dyadic_theta_frame GrowthBounds.combined_hypotheses.lieTrace_divisibility_bound) (GrowthBounds.combined_hypotheses.eqn (ZilberPinkAssembly3.uniform_height_key_assembly ⟨⟩) GrowthBounds.combined_hypotheses.cut) (GrowthBounds.J.htBound6)

theorem normalized_model_identities {n : ℕ} (hn : 5 ≤ n) : G.DistanceBounds (n + 1) :=
  have hUnitResult := optimal_assembled_bundle ⟨⟩
  have l := optimal_lie_block_assembly ⟨⟩
  have b := optimal_minor_assembly ⟨⟩
  have go := G.growthFunctionExists_of_tower towerGrowthStatement_holds (hn.trans n.le_succ)
  have al := MixedShimura2.C.dimension_formula_of_inputs hUnitResult l b.hB1 go b.hMLeB2 b.reductionBound b.hThetaSum b.hBoundInput4 b.hDepth8 b.hBoundInput3
  have fa := MixedShimura2.AnalyticUniformization.lower_bound_and_monodromy MixedShimura2.AnalyticUniformization.jetIndex_package (optimal_uniformization_ext ⟨⟩) go
  have ju := MixedShimura2.curve_lift_criterion_of_inputs hUnitResult l (optimal_theta_assembly ⟨⟩) b (optimal_fiber_composite ⟨⟩) go al fa.1
  have hOptimalResult := MixedShimura2.lift_invariance_of_inputs hUnitResult l b go al
  ⟨go, MixedShimura2.C.level_statement_of_inputs hUnitResult l b.hB1 go b.hMLeB2 b.hDepth8, al, MixedShimura2.C.successor_statement_of_inputs hUnitResult l b.hB1 (G.growthFunctionExists_of_tower towerGrowthStatement_holds hn) b.hMLeB2 b.hThetaSum b.hDepth8,
    fa.1, fa.2, ju, hOptimalResult, MixedShimura2.combined_of_lift_inputs hUnitResult l b go ju hOptimalResult, MixedShimura2.Special2.K.weight_compatible_statement_holds _⟩

theorem hWeight4 : G.DistanceBounds 6 := normalized_model_identities le_rfl
theorem hPowLe15 : G.DistanceBounds 7 := normalized_model_identities (by norm_num)
theorem hDist8_2 : G.DistanceBounds 8 := normalized_model_identities (by norm_num)
theorem hDist9_2 : G.DistanceBounds 9 := normalized_model_identities (by norm_num)
theorem linearFormsHeightBound_holds : H.LinearFormsHeightBound (GrowthBounds.slotDegree 20) := G.discriminant_bound_twenty (ZilberPinkAssembly3.frobenius_degree_input ⟨⟩)
theorem height_bound_of_global_sections : H.ThetaNullHeightBound2 := G.bound_of_global_sections (global_sections ⟨⟩)
theorem inv2 : H.InvariantCoordinateProductMemField := G.product_relation_of_torsion hPowLe15.hSpecialInput
theorem heightLieStatement_holds : L.lieSizeHeightBound2 := L.heightLieStatement_holds (mixed_arithmetic_ext ⟨⟩) (mixed_arithmetic_final_bound ⟨⟩) uniformThetaBounds_holds
theorem shearedGrading (g M : ℕ) (l : logT 8 g M) : MixedShimura2.Special2.Lw g M := G.special_lw_of_tower towerGrowthStatement_holds GrowthBounds.J.mem_admissible_iff (l.mono (by norm_num) le_rfl)
  (L.special_statement_of_combined (mixed_arithmetic_ext ⟨⟩) (mixed_arithmetic_final_bound ⟨⟩) uniformThetaBounds_holds (l.approximable_level_step_sub_inv.mono (by norm_num) le_rfl))
theorem coordinateLieEstimate_holds : MixedShimura2.BoundedLiftNormalizerStatement :=
  MixedShimura2.ParabolicLieAlgebraBounds.coordinateLieEstimate_holds (coeff_norm_holds ⟨⟩) (prelim_auxiliary_hypothesis ⟨⟩) (polynomial_perturbation_bounds2 ⟨⟩) (prelim_scaling_input ⟨⟩) (prelim_reduction_hypothesis ⟨⟩) (lie_block_algebra_statement ⟨⟩) (jacobi_group_lift ⟨⟩)
    (mixed_coordinate_statement ⟨⟩) (complex_structure_equivariance ⟨⟩) (mumford_tate_algebra ⟨⟩) (conjugation_transport ⟨⟩) (unipotent_decomposition ⟨⟩)
theorem lieEquationEstimate_holds : MixedShimura2.BoundedLieEquationsStatement :=
  MixedShimura2.ParabolicLieAlgebraBounds.lieEquationEstimate_holds (coeff_norm_holds ⟨⟩) (prelim_auxiliary_hypothesis ⟨⟩) (polynomial_perturbation_bounds2 ⟨⟩) (prelim_scaling_input ⟨⟩) (prelim_reduction_hypothesis ⟨⟩) (lie_block_algebra_statement ⟨⟩) (jacobi_group_lift ⟨⟩)
    (mixed_coordinate_statement ⟨⟩) (complex_structure_equivariance ⟨⟩) (mumford_tate_algebra ⟨⟩) (conjugation_transport ⟨⟩) (unipotent_decomposition ⟨⟩)

structure CombinedHypotheses : Prop where
  iso : LinearDescentOfTrivialTorsionFiber
  polynomial_cut_statement_holds : BoundedThetaChartEquations
  left_independent_input_proof : CountingToAnalyticCurve
  bounded_family_statement_holds : LiftedCountingEstimates
  hb : FiniteDegreeReductionBound
  radius2 : HeightGapAlternative
  level_from_height_bound : levelFromHeightBound
  sl : BoundedLieDecomposition
  pair : BoundedLieCorrespondenceEquations
  admissible_of_index : HeightAlternativeFromEstimates
  exists_galois_lift : PointBoundsFromAuxiliaryInputs
  size : ∀ g M r 𝔲 (D : MixedShimura2.AsympMonotone g r M 𝔲) R, logT 9 g M → layeredSizeAtMost g r M R → D.KernelTestBounds (MixedShimura2.siegelBlockMatrices g r) (GrowthBounds.E 9 R)

theorem countingCurve_statement_holds (c : CountingToAnalyticCurve) : SpecialCountAndDegreeBounds :=
  S.countingCurve_statement_holds GrowthBounds.smul_up_eq_self (optimal_assembled_bundle ⟨⟩) (optimal_lie_block_assembly ⟨⟩) (optimal_minor_assembly ⟨⟩) N.siegel_reduction_bounds uniformThetaBounds_holds c hWeight4.alg lieEquationEstimate_holds

theorem lifted_finiteness_count_of_combined_hypotheses (o : CombinedHypotheses) : LiftedFinitenessCount :=
  optimal_bounds_of_point_and_special (optimal_level_structure_spec ⟨⟩) (G.homogeneousHeight_holds hDist9_2.alg o.size)
    (o.exists_galois_lift K.hRelation3 o.iso o.polynomial_cut_statement_holds o.bounded_family_statement_holds o.level_from_height_bound (o.admissible_of_index o.bounded_family_statement_holds o.hb o.radius2) o.sl o.pair) (countingCurve_statement_holds o.left_independent_input_proof)
    (A.all GrowthBounds.smul_up_eq_self (box_aux_index_ext ⟨⟩))

theorem combine_explicit_coordinate_bounds (o : CombinedHypotheses) : EffectiveMixedZilberPink ∧ EffectiveJacobiZilberPink :=
  MixedShimura2.ProjectiveTransfer.importedMixedShimuraEffectiveBound (optimal_assembled_bundle ⟨⟩) (optimal_lie_block_assembly ⟨⟩) (optimal_theta_assembly ⟨⟩) (optimal_minor_assembly ⟨⟩) (optimal_composite_extension ⟨⟩) uniformThetaBounds_holds hWeight4.alg hWeight4.hKappaInput
    (lifted_finiteness_count_of_combined_hypotheses o)

end ZilberPink3.J
