/- Reading edition
Combines many analytic, arithmetic and group-theoretic hypotheses into the final
statement, and derives effective Siegel and normal form statements by weakening explicit
entry bounds.
-/

import P.Siegel.A.AnalyticInputsSecondAssembly
import P.Siegel.C.CongruenceModulusAssembly
import P.Siegel.E.ExplicitTowerBoundsCollection
import P.AdditionalResults.E.EffectiveMatrixBoundAssembly
import P.Siegel.L.LieSizeAndEntryBounds
import P.MixedShimura.P.ProductActionsOnSiegelPairs
import P.MixedShimura.E.ExplicitBoundStatementsAndCardinalities
import P.MixedShimura.E.EffectiveCountingAssemblies
import P.MixedShimura.E.EffectiveMainReductionAssembly
import P.MixedShimura.L.LineBoundsAndApproximableReduction
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.uniformHeightOrSubspace
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf)
open MvPolynomial (eval)

theorem orbit_divisibility_bound_holds : PrimeAvoidingLevelStatement := gram_bound_of_one_point_positivity (scaled_adjoint_product_nonneg nonvanishing_short_word common_nonvanishing_element) integer_lattice_cramer_bounds_holds

theorem main_statement_of_auxiliary_inputs (F : G.Frame2) (exists_singleton_norm_lower_bound : hCoordBounds) (locUnif : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (hBlock5 : BlockLieProducts) (u1 : AnalyticUniformization.hNeg) (hFirstCond : AnalyticUniformization.hOneLeJ) (hSum8 : AnalyticUniformization.hLambdaBounds)
    (hAnalyticInput9 : AnalyticUniformization.ActionCocycleIdentities) (hStep53 : AnalyticUniformization.hJCube) (hUniform12 : AnalyticUniformization.AdjointRepresentationExists) (hUniformization : AnalyticUniformization.PolynomialComplementConnected) (hRecursiveBound : AnalyticUniformization.recursive_bound_spec) (coveringMap_holds : AnalyticUniformization.CoverIsCoveringMap) (analyticContinuation_holds : AnalyticUniformization.AnalyticLiftingUpperHalfPlane) (hPowEq19 : AnalyticUniformization.LatticeSpanProperty)
    (mon : AnalyticUniformization.CanonicalHeightBoundForInducedHom) (hRigidity : AnalyticUniformization.RationalLieSubalgebraExists) (hAtZero3 : ThetaMatrixArithmetic.hFirstFamily) (hAdmissible42 : UnipotentDecompositionStatement) (hReduction12 : AlgebraicMonodromyLieStatement) (red : EffectiveReductionStatement) (hStep72 : EffectiveSiegelLemmaStatement) (ms : EffectiveNormalFormStatement) : ApproximableReductionStatement :=
  have l1 := F.l1
  have routing_lower_bound := F.routing_lower_bound
  have h2 := haAux6 hFirstCond hSum8 hStep53 hA7
  have e1 := gram_bound_holds l1 routing_lower_bound
  have en := bound_of_coefficient_gram l1 routing_lower_bound
  have c := selectCoordinateBlock hSum8 hStep53 chain_field_results h2 e1
  have hAux1 := joined_in_thickening path_and_homotopy_lifting avoiding_retraction_exists
  have b := N.polynomial_bound_statement_of_inputs l1 routing_lower_bound hSum8 F.rho_inv_mul_rho F.base_ad_cube_mul_vec
  have a := MainReduction3.scaleFilter routing_lower_bound F.rho_inv_mul_rho F.base_ad_cube_mul_vec F.hPullData F.auxInput6 hAdmissible42
  have hAux2 := IntegralBounds.analytic_curve_counting_of_siegel hStep72
  have hGF := G.statement_of_frame_bot F
  have t1 := Siegel2.uniformHeightOrSubspace.G.stabilizer_centralizer_inputs_hold
  MixedShimura2.Special2.approximable_reduction_holds en l1 routing_lower_bound overflow_le_bucket_capacity hSum8 hStep53 hAnalyticInput9 (Siegel2.IsKeyConsistent.doubling_compatibility_assembly l1 hSum8 hStep53 Siegel2.IsKeyConsistent.blockDiag_package) hUniform12 (Siegel2.IsKeyConsistent.tensor_polynomial_family_compat u1 hStep53) hPowEq19 mon hRigidity
    e1 c (periodStatement hSum8 hStep53 e1 (haLower2 h2 e1) wittVariables (Siegel2.uniformHeightOrSubspace.remaining_condition h2 e1)) F.rho_inv_mul_rho F.base_ad_cube_mul_vec F.hPullData F.hRegular18
    (lifted_period_statement_holds hAnalyticInput9 hRecursiveBound coveringMap_holds analyticContinuation_holds continuous_lift_unique (analytic_disc_lift analyticContinuation_holds) hAux1 (separated_sets_step_bound straight_path_chain_bound) (assemble_height_transfer chain_field_results)
      (generic_join_transfer hUniformization generic_root_count_bound local_separation_of_slices hAux1) complement_connected_dense (local_section_joins_base path_and_homotopy_lifting generic_root_count_bound) h2 e1 c exists_algIndep_near
      (bounded_constant_of_reduction_inputs generic_root_count_bound IntegerRelationBound.sector_and_auxiliary_inputs FrobeniusInputs.polynomial_coeff_estimate nonvanishing_near_int_point)) hReduction12
    (MainReduction3.effective_main_assembly en routing_lower_bound hSum8 hStep53 e1 c (exists_const_smul_of_torsion_lifts h2 e1 c hScaledBound) F.rho_inv_mul_rho F.base_ad_cube_mul_vec F.hPullData F.auxInput6 hGF b (arithmetic_reduction_statement_holds l1 routing_lower_bound hAtZero3) a
      (MainReduction3.effective_level_propagation_proof hSum8 locUnif overflow_le_bucket_capacity hBlock5 (ThetaAndLieBounds.lie_size_exponent_bound overflow_le_bucket_capacity explicit_projection_entry_bound) (Siegel2.uniformHeightOrSubspace.G.cell_projection_bounds_of_estimates l1 exists_singleton_norm_lower_bound locUnif overflow_le_bucket_capacity t1 (Siegel2.uniformHeightOrSubspace.G.complex_structure_bound_step l1 t1))
        (IntegerRelationBound.bound_of_inputs2 l1 en t1 IntegerRelationBound.cubic_shift_factorization_holds) (IntegerRelationBound.chain_bound_of_inputs l1 routing_lower_bound integer_lattice_cramer_bounds_holds t1 (heightBound_of_stabilizer t1) (Siegel2.uniformHeightOrSubspace.G.pairing_mem_span_conj l1 routing_lower_bound t1)))
      (MainReduction3.effective_admissibility_proof l1 routing_lower_bound F.rho_inv_mul_rho F.base_ad_cube_mul_vec a hAux2 (uniform_entry_bound_of_projection l1 ThetaMatrixArithmetic.effective_invariant_projection_bound))
      (MainReduction3.effective_many_translates_proof red hSum8 hStep53 h2 e1 F.rho_inv_mul_rho F.base_ad_cube_mul_vec F.hPullCompat F.auxInput6 hAdmissible42 ms hGF b (N.reduced_bound_statement_of_inputs l1 routing_lower_bound explicit_reduced_metric_bounds F.rho_inv_mul_rho F.base_ad_cube_mul_vec) (IntegralBounds.lattice_span_of_lie_and_jacobi F.m1 F.rho_inv_mul_rho) hAux2)
      (MainReduction3.generator_invariance_proof routing_lower_bound F.rho_inv_mul_rho F.hPullCompat F.auxInput6 hGF))

theorem effective_siegel_of_explicit_bound (h : SmallIntegerSolutionStatement) : EffectiveSiegelLemmaStatement := fun κ _ R a b => (h κ R a b).imp fun _ x => ⟨GrowthBounds.up x.1, x.2⟩
theorem effective_normal_form_of_explicit_bound (h : BoundedLiftNormalizerStatement) : EffectiveNormalFormStatement := fun g r c h0 R a b d e => (h g r c h0 R a b d e).imp fun _ x => ⟨GrowthBounds.up x.1, x.2⟩

end MixedShimura2.Special2
