/- Reading edition
Packages the hypotheses on a theta scheme as frame statements at fixed levels, including
inequalities, adapted bases, integrality, and torsion inputs, and derives combined frame
statements from them.
-/

import P.SpecialSubvarieties.F.FaithfulActionComponentBound
import P.SpecialSubvarieties.L.LiftedFinitenessTheorem
import P.Shimura.S.SecondaryBranchBoundMonotonicity
import P.Shimura.P.ProductBranchHeightBounds
import P.SpecialSubvarieties.P.ParameterCountArithmeticBound
import P.SpecialSubvarieties.U.UniformCoordinateDefinability
import P.SpecialSubvarieties.H.HeightInputsAssembly
import P.SpecialSubvarieties.L.LevelBoundFromHeightBound
import P.Shimura.E.ExplicitAlgebraicHeightEstimates
import P.SpecialPoints.H.HeightBoundsFromImportedPeriodData
import P.SpecialSubvarieties.P.ProductCoordinateElimination
import P.SpecialSubvarieties.L.LevelReductionAndIteratedGrowth
import P.SpecialSubvarieties.W.WeightedCutOutMonotonicity
import P.SpecialSubvarieties.P.ProductDatumBoundAndMainAssembly
import P.SpecialSubvarieties.R.RationalRowSpanJoinBound
import P.SpecialSubvarieties.P.ProductDomainOrbitBounds
import P.Shimura.R.RelationBoundsOverFieldExtensions
import P.Shimura.S.ShearProportionalityAssembly
import P.Shimura.S.SecondaryDiscriminantEstimate
import P.Shimura.G.GaloisOrbitLevelAlternative
import P.SpecialSubvarieties.I.IteratedGrowthStatement
import P.SpecialSubvarieties.A.AckermannIterateBounds
import P.PureShimura.H.HeightBoundedSubspaceDescent
import P.SpecialPoints.A.AlgebraicFrameConsequences
import P.SpecialPoints.I.IntegralVectorsFromKillingPairings

set_option autoImplicit false
namespace ShimuraComponentBounds.J
open PureShimura2 MixedShimura3 MixedShimura3.ZilberPinkAssembly
open PureShimuraBounds2 (MonotoneWithAckermannLowerBound StrongGrowth hxPolar)
open PureShimuraBounds2.J (B)
open PureShimuraBounds2.K.everyAtom ZilberPink3.J
theorem group_compatibility_of_lifts : AtIteratedScale 6 0 CompatibleLevelSubgroup := fun F g _ => EffectiveIndex.iterated_statement_holds geometric_arithmetic_inputs lie_and_local_inputs algebraic_height_properties hDist9_2.good F g
structure CoreHypotheses2 (S : Scheme2) : Prop where
  (hNormHeight2 : ∀ D, PureShimuraBounds2.SourceSlot (S.C D)) (exists_scheme_bound_of_orthogonality : uniformKernelLevelBound S)
  a : AtIteratedScale 16 900 fun F => StrongGrowth F ∧ PureShimuraBounds2.ExplicitInequalities2 F S ∧ PureShimuraBounds2.AdaptedPolynomialBasis F ∧ PureShimuraBounds2.sourceTorsionLevel F
  (logDetDefect : AtIteratedScale 16 900 PureShimuraBounds2.ValuationMatrixBounds.DefinableBasicSetsAtPeriodPoints) (ge : AtIteratedScale 16 900 PureShimuraBounds2.HeightSizeComparisons.EffectiveDomainAndChartBounds) (inner_frame_apply_eq_matrix_sum : AtIteratedScale 16 900 (PureShimuraBounds2.ThetaChartSetup.BoundedThetaSetupExists · S)) (sub : AtIteratedScale 16 900 PureShimuraBounds2.LatticeExpressionJoinBound.BoundedSubdatumBasis)
  (paired_bounds_of_height_and_growth : AtIteratedScale 16 900 PureShimuraBounds2.ThetaChartSetup.TorsionEmbeddingInputs) (val : AtIteratedScale 16 900 (PureShimuraBounds2.ThetaChartSetup.CanonicalThetaValueBounds · S)) (fixesLowVectors_iff_dvd : AtIteratedScale 16 900 (uniformImportedInputs · S)) (model_bound_of_growth_and_coordinates : AtIteratedScale 16 900 PureShimuraBounds2.PeriodCoordinatesSatisfyDomain)
  hBounds2 : AtIteratedScale 16 900 fun F => ∀ D R, PureShimuraBounds2.isBoundedDatum D R → PureShimuraBounds2.H.Support2 S D (F R)
  (eventualDomainAndChartBounds : PureShimuraBounds2.HeightSizeComparisons.EventualDomainAndChartBounds) (ac : PureShimuraBounds2.ThetaChartSetup.ChartsFromBoundedThetaData) (cls : PureShimuraBounds2.ThetaCoordinateBounds.SchemeClassFromZeroBound) (controlledTensor : PureShimuraBounds2.ThetaCoordinateBounds.CompactProjectiveRealization) (bounded_projective_closure_reduction : PureShimuraBounds2.ThetaCoordinateBounds.BoundedProjectiveClosure) (relation_consequence_of_bounds : PureShimuraBounds2.Ackermann2.MinimalSubspaceSpanBound) (hTagSpec : PureShimuraBounds2.Ackermann2.uniformSiegelLevelEstimates)
  (hThetaField : PureShimuraBounds2.Ackermann2.thetaFieldBoundFromCommutingSpan) (height_of_polynomial_bound : PureShimuraBounds2.Ackermann2.algebraicBoundFromFieldAndHeight) (localLift : PureShimuraBounds2.Z.everyAtom.CompatibilityConditions)
theorem projectiveNumerator {S : Scheme2} (x : CoreHypotheses2 S) : AtIteratedScale 16 900 (TenVarPoly · S) := fun F g l =>
  let ⟨a, b, c, d⟩ := x.a F g l; ⟨a, x.hNormHeight2, b, c, d, x.exists_scheme_bound_of_orthogonality, up main_reduction 16 900 (by decide) (by decide) F g l⟩
theorem mid {S : Scheme2} (x : CoreHypotheses2 S) : AckermannComponentBoundsForm := by
  have projectiveNumerator := projectiveNumerator x
  have hBaseInput := PureShimura2.LinearGroup.HeightBoundedSubspaces.integral_descent_of_height_bounds
  have hNInput := Siegel2.N.siegel_reduction_bounds
  have hFInput := MatrixPresentation.secondary_discriminant_holds geometric_arithmetic_inputs.G.f.fieldTag
  have pd : AtIteratedScale 6 1 boundedProductDatum := fun _ g _ => DomainPointBounds.product_bound_iter g auxiliary_generator_inputs.pd
  have growth_statement_of_inputs : AtIteratedScale 6 0 LieSpanEnlargement := fun _ g _ => GenericValueBounds.growth_statement_of_inputs geometric_arithmetic_inputs (BundledAxiomProjections.coeff_norm_holds ⟨⟩) (BundledAxiomProjections.prelim_auxiliary_hypothesis ⟨⟩) (BundledAxiomProjections.polynomial_perturbation_bounds2 ⟨⟩) (BundledAxiomProjections.prelim_scaling_input ⟨⟩) (BundledAxiomProjections.prelim_reduction_hypothesis ⟨⟩) g
  have coefficient_reduction_iter := intStep (X := (TenVarPoly · S)) (Y := JoinLevelBound) (fun _ g p => DomainPointBounds.coefficient_reduction_iter g hBaseInput p.red) projectiveNumerator
  have hIntStep := intStep (Y := PureShimuraBounds2.EffectiveBounds3.uniformIntegralVectorBound) PureShimuraBounds2.Ackermann2.PolynomialGrowthEstimates.uniform_integral_vector_bound x.logDetDefect
  have iterated_bound_holds2 := intStep (Y := (RefinementExists · S)) (fun _ g (p : TenVarPoly _ S ∧ _) => GraphAvoidanceCharts.iterated_bound_holds2 lie_and_local_inputs geometric_arithmetic_inputs auxiliary_generator_inputs.t1 certificateBoxes hBaseInput S g p.1.red p.2) (hAnalytic2 (up projectiveNumerator 16 901) hIntStep)
  have two := intStep (X := (TenVarPoly · S)) (Y := DiagonalJoinBound) (fun F _ p => T.secondaryBranch_holds geometric_arithmetic_inputs lie_and_local_inputs hBaseInput F S p) projectiveNumerator
  have fa := fun k h S e => (MixedCoordinateModels.ZilberPinkAssembly.analytic_inputs (k := k) h S e).2
  have hFamilySeven := MixedCoordinateModels.ZilberPinkAssembly.compatibility_of_successive_data (k := 7) le_rfl
  have hFamilyEight := MixedCoordinateModels.ZilberPinkAssembly.compatibility_of_successive_data (k := 8) (by decide)
  have hFamilyNine := MixedCoordinateModels.ZilberPinkAssembly.compatibility_of_successive_data (k := 9) (by decide)
  have hFiniteBranch : AtIteratedScale 16 (2 + 900) fun F => AnalyticCurveCounting F S ∧ PairedCurveCounting F S ∧ SmallPointCounting F S := PureShimuraBounds2.J.AtIteratedScale.of_two_more_iterations fun F g l => C.all geometric_arithmetic_inputs lie_and_local_inputs algebraic_height_properties x.eventualDomainAndChartBounds x.ac towerGrowthStatement_holds (projectiveNumerator F g l).inducedMap
    (x.ge F g l) (x.inner_frame_apply_eq_matrix_sum F g l) (linear_input_of_heights ⟨⟩) (lie_input_of_heights ⟨⟩) (auxiliary_linear_input ⟨⟩) hNInput lieEquationEstimate_holds (projectiveNumerator F g l).red
  have hFiniteTwoParts : AtIteratedScale 16 911 fun F => AnalyticCurveCounting F S ∧ PairedCurveCounting F S := fun F g l => (up hFiniteBranch 16 911 (by decide) (by decide) F g l).imp_right And.left
  have hProjSpec : AtIteratedScale 16 911 (SmallPointCounting · S) := fun F g l => (up hFiniteBranch 16 911 (by decide) (by decide) F g l).2.2
  have hs : AtIteratedScale 16 (2 + 900) (WeaklySpecialComplexity · S) := PureShimuraBounds2.J.AtIteratedScale.of_two_more_iterations fun F g l => H.htSpec geometric_arithmetic_inputs lie_and_local_inputs (ZilberPinkAssembly2.integer_log_height ⟨⟩) (heights_statement ⟨⟩) (height_consequence ⟨⟩) (BundledAxiomProjections.lambda_bounds_hold ⟨⟩)
    (BundledAxiomProjections.analytic_uniformization_conjugation ⟨⟩) analytic_frame_coordinates (ZilberPinkAssembly2.numerical_bounds2 ⟨⟩) uniformThetaBounds_holds polynomial_cut_statement_holds htSpec theta_base_compat hFamilyEight.cl hFamilyEight.quadratic_limit_of_bounded_defect defectIdeal x.cls x.controlledTensor x.bounded_projective_closure_reduction hBaseInput x.relation_consequence_of_bounds x.hTagSpec x.hThetaField x.height_of_polynomial_bound _ S
    (PureShimuraBounds2.J.ground_iterated_scale g _) (projectiveNumerator F g l).nm (projectiveNumerator F g l).red (x.sub F g l) (x.logDetDefect F g l) (x.paired_bounds_of_height_and_growth F g l) (x.val F g l)
  have hIntStepR := intStep (Y := (HeightGapAlternative · S)) (fun _ g p => R.level_bound_of_height_bound g p) x.hBounds2
  have hIntStepZ := intStep (X := (TenVarPoly · S)) (Y := (LevelChangeComparison · S)) (fun _ g p => RelationInput.assemble_secondary_height_bound geometric_arithmetic_inputs o.theta_congruence_up_to_sign o.inertia_prime_dvd_discriminant kerFixedField PureShimuraBounds2.Z.ThetaRatiosAndUnitValues.normalized_theta_chart_bounds (PureShimuraBounds2.Z.everyAtom.theta_ratio_bound_of_congruence x.localLift) g p.nm p.red) projectiveNumerator
  have sz : AtIteratedScale 17 0 (uniformIntegralSizeFromHeight · S) := lo (m := 16) (i := 900) holds_of_height_nonneg 0 2 (fun F _ (p : TenVarPoly F S ∧ _) =>
    PureShimuraBounds2.Z.assemble_auxiliary_height_bound (BundledAxiomProjections.special_base_input ⟨⟩) x.localLift hFInput F S p.1.inducedMap p.1.nm p.2) (hAnalytic2 projectiveNumerator x.fixesLowVectors_iff_dvd)
  have hHeightBound := hJT (MixedShimura3.J.secondary_branch_of_bounded_inputs geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs (height_consequence ⟨⟩) (linear_input_of_heights ⟨⟩) (lie_input_of_heights ⟨⟩) (auxiliary_lie_input ⟨⟩) (eq_zero_of_zsmul_eq_zero2 ⟨⟩) (ZilberPinkAssembly2.degree_height_comparison ⟨⟩) hNInput le_rfl hFamilySeven.lb.good hFamilySeven.mod hFamilySeven.quadratic_limit_of_bounded_defect
    hFamilySeven.alg hFamilySeven.jump2) (up projectiveNumerator 16 911) (hAnalytic2 (up pd 16 911) (hAnalytic2 (up two 16 911) hFiniteTwoParts))
  have deg := hJT (extendedDegree.commutator_eq_two_mul geometric_arithmetic_inputs lie_and_local_inputs (height_consequence ⟨⟩) (linear_input_of_heights ⟨⟩) (auxiliary_lie_input ⟨⟩) GrowthBounds.smul_up_eq_self hNInput uniformThetaBounds_holds lieEquationEstimate_holds algebraic_height_properties) (up projectiveNumerator 16 911) hProjSpec
  have hHeightBoundAlg := hJT (BoundedDatumAssembly.main_statement_of_inputs2 geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs (linear_input_of_heights ⟨⟩) hDist8_2.good hFamilyEight.alg (fa 8 le_rfl)) (up projectiveNumerator 16 920) (up hs 16 920)
  have fac : AtIteratedScale 16 921 (embeddingFactorizationBound · S) := fun F g l => (hHeightBoundAlg F g l).2
  have mk := intStep (X := (TenVarPoly · S)) (Y := (GaloisConjugateCompat · S)) (fun _ g p => ThetaConjugacy.flip_conjugacy_enlarged_bound g p.nm geometric_arithmetic_inputs auxiliary_generator_inputs hDist8_2.good) projectiveNumerator
  have rel := hJT (T.main_of_finiteness_inputs geometric_arithmetic_inputs lie_and_local_inputs (linear_input_of_heights ⟨⟩) hDist8_2.good (MixedShimura2.C.bounded_model_existence_holds geometric_arithmetic_inputs.G geometric_arithmetic_inputs.l geometric_arithmetic_inputs.b.hB1 geometric_arithmetic_inputs.b.hMLeB2 geometric_arithmetic_inputs.b.hDepth8) hBaseInput (fa 8 le_rfl))
    (up projectiveNumerator 16 920) (hAnalytic2 (up pd 16 920) (up hs 16 920))
  have hLowerStep : AtIteratedScale 18 0 (FieldExtensionHeightGap · S) := lo (m := 17) (i := 920) monotone_subdatum_bound 0 1 (fun F _ (p : _ ∧ _ ∧ _ ∧ _) =>
    MatrixPresentation.main_of_level_alternative geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs (ZilberPinkAssembly2.paired_row_from_product ⟨⟩) o.t2 o.zilber_pink_of_orthogonal_to_both PureShimuraBounds2.Ackermann2.PolynomialGrowthEstimates.uniform_integral_vector_bound hFInput F S p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hAnalytic2 (up projectiveNumerator 17 920) (hAnalytic2 (up x.logDetDefect 17 920) (hAnalytic2 (up hIntStepR 17 920) (up sz 17 920))))
  have hIntStepConj := intStep (Y := (LiftedSourceBounds · S)) (fun F g (p : TenVarPoly F S ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) => Bridge.adjoint_separation_assembly geometric_arithmetic_inputs auxiliary_generator_inputs auxiliary_generator_inputs.conj (linear_input_of_heights ⟨⟩) kerFixedField
    (HeightInputs3.main_height_assembly algebraic_height_properties defectIdeal kerFixedField) hDist8_2.good hFamilyEight.alg hFamilyEight.hLevelEight (MixedShimura2.Special2.conjugate_count_bound_holds geometric_arithmetic_inputs.G geometric_arithmetic_inputs.l geometric_arithmetic_inputs.b uniformThetaBounds_holds) combined_hypotheses.hb combined_hypotheses.radius2 g p.1.nm p.2.1 p.2.2.1
    p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) (hAnalytic2 (up projectiveNumerator 18 930) (hAnalytic2 (up mk 18 930) (hAnalytic2 (up hIntStepZ 18 930) (hAnalytic2 (up hHeightBound 18 930)
    (hAnalytic2 (up hIntStepR 18 930) (hAnalytic2 (up sz 18 930) (up hLowerStep 18 930)))))))
  have hHeightMod := hJT (RelationInput.assemble_relation_input_bundle geometric_arithmetic_inputs lie_and_local_inputs kerFixedField (BundledAxiomProjections.mixed_arithmetic_ext ⟨⟩) uniformThetaBounds_holds heightLieStatement_holds) (up projectiveNumerator 16 901) mk
  have hHeightNine := hJT (descent_tree_of_inputs geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs o.consequence_of_common_and_shared (heights_statement ⟨⟩) (height_consequence ⟨⟩) (linear_input_of_heights ⟨⟩) (linear_height_consequence ⟨⟩) (model_state_input ⟨⟩) (parameter_conjugation_input ⟨⟩) hFamilyNine.mod hFamilyNine.rel hFamilyNine.lie_domain_cover_of_algebraicity hFamilyNine.alg hDist9_2.alg
    (fun _ _ => MixedCoordinateModels.residue_zero_iff_exists_nsmul) exists_int_lift_of_reduction) (up projectiveNumerator 18 931) (hAnalytic2 (up pd 18 931) (hAnalytic2 (up mk 18 931) (hAnalytic2 (up growth_statement_of_inputs 18 931) (hAnalytic2 (up coefficient_reduction_iter 18 931)
    (hAnalytic2 (up iterated_bound_holds2 18 931) (hAnalytic2 (up rel 18 931) (hAnalytic2 (up fac 18 931) hIntStepConj)))))))
  have zp : AtIteratedScale 19 1 (LiftedFinitenessCount · S) := lo (m := 18) (i := 932) (parameter_poly_bound_mono geometric_arithmetic_inputs.h0) 1 1 (fun F g (p : _ ∧ _ ∧ _ ∧ _ ∧ _) =>
    parameter_bound_factorial_smul geometric_arithmetic_inputs.h0 (linear_input_of_heights ⟨⟩) (auxiliary_linear_input ⟨⟩) point2 ShimuraComponentBounds.J.exists_galois_lift (ZilberPink3.A.all GrowthBounds.smul_up_eq_self (BundledAxiomProjections.box_aux_index_ext ⟨⟩)) g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (hAnalytic2 (up fac 18 932) (hAnalytic2 (up hHeightBound 18 932) (hAnalytic2 (up deg 18 932) (hAnalytic2 (up hHeightMod 18 932) hHeightNine))))
  have al : AtIteratedScale 20 0 (boundedOptimalBounds · S) := lo (m := 19) (i := 930) monotone_parameter_bound 0 1 (fun F _ (p : _ ∧ _ ∧ _) => EntrywiseAnalyticAt.tower_bound_of_inputs geometric_arithmetic_inputs GrowthBounds.smul_up_eq_self
    (ZilberPinkAssembly3.frobenius_degree_input ⟨⟩) complex_equivalence_extension defectIdeal algebraic_height_properties kerFixedField PureShimuraBounds2.U.scale2 (EntrywiseAnalyticAt.sum_single_mul_eq (ZilberPinkAssembly2.n_side_input ⟨⟩) lie_and_local_inputs.cone lie_and_local_inputs.lv lie_and_local_inputs.base (ZilberPinkAssembly2.local_expansion_closure ⟨⟩) (ZilberPinkAssembly2.key_consistency ⟨⟩) S)
    matrixBlock theta_base_compat (statement_of_product_embedding product_embedding_compat) product_embedding_compat p.1 p.2.1 p.2.2 lie_and_local_inputs (height_consequence ⟨⟩) (linear_input_of_heights ⟨⟩) ShimuraComponentBounds.J.change_support_weight_bound)
    (hAnalytic2 (up projectiveNumerator 19 930) (hAnalytic2 (up fac 19 930) (up zp 19 930)))
  have hHeightBase := hJT (SpecialSubvarietyBounds.main_estimate_of_inputs geometric_arithmetic_inputs lie_and_local_inputs GrowthBounds.smul_up_eq_self (ZilberPinkAssembly2.finitely_generated_from_family ⟨⟩) (linear_input_of_heights ⟨⟩) (derived_linear_input ⟨⟩) theta_base_compat closedness_statement (fa 9 (by decide)) algebraic_height_properties PureShimuraBounds2.B.HeightLinearAlgebra.exists_generalized_inverse_of_bounded_height hBaseInput siegel_tests_exist
    (IsProductDecomp.sum_inclusion_projection PureShimuraBounds2.B.HeightLinearAlgebra.exists_generalized_inverse_of_bounded_height) (IsProductDecomp.main_of_inputs9 geometric_arithmetic_inputs lie_and_local_inputs (structural_identity ⟨⟩) galois_equivariant_theta_ratios) homogeneous_separation sector_and_auxiliary_inputs) (up projectiveNumerator 16 920) (hAnalytic2 (up x.model_bound_of_growth_and_coordinates 16 920) (up deg 16 920))
  have g := PureShimuraBounds2.J.ground_base_scale (m := 20) (by decide)
  obtain ⟨p, hProjNum, hCopyIndex, hGroupCompat, hHeights⟩ := hAnalytic2 (up projectiveNumerator 20 940) (hAnalytic2 (up bounded_factorization_frame 20 940) (hAnalytic2 (up group_compatibility_of_lifts 20 940) (hAnalytic2 (up hHeightBase 20 940)
    (up al 20 940)))) _ g le_rfl
  exact LevelChoiceProof.adjoin_eq_top_of_tower_generators theta_base_compat descent_of_optimal_bound closedness_statement hom_isSaturated finiteIndex _ S p.inducedMap
    (fun R r => (PureShimuraBounds2.J.fin (by decide) (by decide) R r).trans (ack_mono_left R (by decide))) p.nm hProjNum hCopyIndex hGroupCompat hHeights
end ShimuraComponentBounds.J
