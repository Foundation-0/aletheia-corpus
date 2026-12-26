/- Reading edition
Derives frame statements at higher levels from the bundled core hypotheses. They give the
finiteness, special image, and orbit bounds jointly, together with an auxiliary statement.
-/

import P.SpecialSubvarieties.C.CoreHypothesisBundle

set_option autoImplicit false
namespace ShimuraComponentBounds.J
open PureShimura2 MixedShimura3 MixedShimura3.ZilberPinkAssembly
open PureShimuraBounds2 (MonotoneWithAckermannLowerBound StrongGrowth hxPolar)
open PureShimuraBounds2.J (B)
open PureShimuraBounds2.K.everyAtom ZilberPink3.J
theorem frame_bounds_of_core_hypotheses {S : Scheme2} (x : CoreHypotheses2 S) : AtIteratedScale 19 930 (fun F => embeddingFactorizationBound F S ∧ WeaklySpecialComplexity F S ∧ LiftedFinitenessCount F S) ∧ AtIteratedScale 19 930 (EmbeddingUniformBounds · S) := by
  have hAtX := projectiveNumerator x
  have hBaseInput := PureShimura2.LinearGroup.HeightBoundedSubspaces.integral_descent_of_height_bounds
  have hNInput := Siegel2.N.siegel_reduction_bounds
  have hFInput := MatrixPresentation.secondary_discriminant_holds geometric_arithmetic_inputs.G.f.fieldTag
  have pd : AtIteratedScale 6 1 boundedProductDatum := fun _ g _ => DomainPointBounds.product_bound_iter g auxiliary_generator_inputs.pd
  have growth_statement_of_inputs : AtIteratedScale 6 0 LieSpanEnlargement := fun _ g _ => GenericValueBounds.growth_statement_of_inputs geometric_arithmetic_inputs (BundledAxiomProjections.coeff_norm_holds ⟨⟩) (BundledAxiomProjections.prelim_auxiliary_hypothesis ⟨⟩) (BundledAxiomProjections.polynomial_perturbation_bounds2 ⟨⟩) (BundledAxiomProjections.prelim_scaling_input ⟨⟩) (BundledAxiomProjections.prelim_reduction_hypothesis ⟨⟩) g
  have coefficient_reduction_iter := intStep (X := (TenVarPoly · S)) (Y := JoinLevelBound) (fun _ g p => DomainPointBounds.coefficient_reduction_iter g hBaseInput p.red) hAtX
  have hIntStep := intStep (Y := PureShimuraBounds2.EffectiveBounds3.uniformIntegralVectorBound) PureShimuraBounds2.Ackermann2.PolynomialGrowthEstimates.uniform_integral_vector_bound x.logDetDefect
  have iterated_bound_holds2 := intStep (Y := (RefinementExists · S)) (fun _ g (p : TenVarPoly _ S ∧ _) => GraphAvoidanceCharts.iterated_bound_holds2 lie_and_local_inputs geometric_arithmetic_inputs auxiliary_generator_inputs.t1 certificateBoxes hBaseInput S g p.1.red p.2) (hAnalytic2 (up hAtX 16 901) hIntStep)
  have two := intStep (X := (TenVarPoly · S)) (Y := DiagonalJoinBound) (fun F _ p => T.secondaryBranch_holds geometric_arithmetic_inputs lie_and_local_inputs hBaseInput F S p) hAtX
  have fa := fun k h S e => (MixedCoordinateModels.ZilberPinkAssembly.analytic_inputs (k := k) h S e).2
  have hFamilySeven := MixedCoordinateModels.ZilberPinkAssembly.compatibility_of_successive_data (k := 7) le_rfl
  have hFamilyEight := MixedCoordinateModels.ZilberPinkAssembly.compatibility_of_successive_data (k := 8) (by decide)
  have hFamilyNine := MixedCoordinateModels.ZilberPinkAssembly.compatibility_of_successive_data (k := 9) (by decide)
  have hFiniteBranch : AtIteratedScale 16 (2 + 900) fun F => AnalyticCurveCounting F S ∧ PairedCurveCounting F S ∧ SmallPointCounting F S := PureShimuraBounds2.J.AtIteratedScale.of_two_more_iterations fun F g l => C.all geometric_arithmetic_inputs lie_and_local_inputs algebraic_height_properties x.eventualDomainAndChartBounds x.ac towerGrowthStatement_holds (hAtX F g l).inducedMap
    (x.ge F g l) (x.inner_frame_apply_eq_matrix_sum F g l) (linear_input_of_heights ⟨⟩) (lie_input_of_heights ⟨⟩) (auxiliary_linear_input ⟨⟩) hNInput lieEquationEstimate_holds (hAtX F g l).red
  have hFiniteTwoParts : AtIteratedScale 16 911 fun F => AnalyticCurveCounting F S ∧ PairedCurveCounting F S := fun F g l => (up hFiniteBranch 16 911 (by decide) (by decide) F g l).imp_right And.left
  have hProjSpec : AtIteratedScale 16 911 (SmallPointCounting · S) := fun F g l => (up hFiniteBranch 16 911 (by decide) (by decide) F g l).2.2
  have hs : AtIteratedScale 16 (2 + 900) (WeaklySpecialComplexity · S) := PureShimuraBounds2.J.AtIteratedScale.of_two_more_iterations fun F g l => H.htSpec geometric_arithmetic_inputs lie_and_local_inputs (ZilberPinkAssembly2.integer_log_height ⟨⟩) (heights_statement ⟨⟩) (height_consequence ⟨⟩) (BundledAxiomProjections.lambda_bounds_hold ⟨⟩)
    (BundledAxiomProjections.analytic_uniformization_conjugation ⟨⟩) analytic_frame_coordinates (ZilberPinkAssembly2.numerical_bounds2 ⟨⟩) uniformThetaBounds_holds polynomial_cut_statement_holds htSpec theta_base_compat hFamilyEight.cl hFamilyEight.quadratic_limit_of_bounded_defect defectIdeal x.cls x.controlledTensor x.bounded_projective_closure_reduction hBaseInput x.relation_consequence_of_bounds x.hTagSpec x.hThetaField x.height_of_polynomial_bound _ S
    (PureShimuraBounds2.J.ground_iterated_scale g _) (hAtX F g l).nm (hAtX F g l).red (x.sub F g l) (x.logDetDefect F g l) (x.paired_bounds_of_height_and_growth F g l) (x.val F g l)
  have hIntStepR := intStep (Y := (HeightGapAlternative · S)) (fun _ g p => R.level_bound_of_height_bound g p) x.hBounds2
  have hIntStepZ := intStep (X := (TenVarPoly · S)) (Y := (LevelChangeComparison · S)) (fun _ g p => RelationInput.assemble_secondary_height_bound geometric_arithmetic_inputs o.theta_congruence_up_to_sign o.inertia_prime_dvd_discriminant kerFixedField PureShimuraBounds2.Z.ThetaRatiosAndUnitValues.normalized_theta_chart_bounds (PureShimuraBounds2.Z.everyAtom.theta_ratio_bound_of_congruence x.localLift) g p.nm p.red) hAtX
  have sz : AtIteratedScale 17 0 (uniformIntegralSizeFromHeight · S) := lo (m := 16) (i := 900) holds_of_height_nonneg 0 2 (fun F _ (p : TenVarPoly F S ∧ _) =>
    PureShimuraBounds2.Z.assemble_auxiliary_height_bound (BundledAxiomProjections.special_base_input ⟨⟩) x.localLift hFInput F S p.1.inducedMap p.1.nm p.2) (hAnalytic2 hAtX x.fixesLowVectors_iff_dvd)
  have hHeightBound := hJT (MixedShimura3.J.secondary_branch_of_bounded_inputs geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs (height_consequence ⟨⟩) (linear_input_of_heights ⟨⟩) (lie_input_of_heights ⟨⟩) (auxiliary_lie_input ⟨⟩) (eq_zero_of_zsmul_eq_zero2 ⟨⟩) (ZilberPinkAssembly2.degree_height_comparison ⟨⟩) hNInput le_rfl hFamilySeven.lb.good hFamilySeven.mod hFamilySeven.quadratic_limit_of_bounded_defect
    hFamilySeven.alg hFamilySeven.jump2) (up hAtX 16 911) (hAnalytic2 (up pd 16 911) (hAnalytic2 (up two 16 911) hFiniteTwoParts))
  have deg := hJT (extendedDegree.commutator_eq_two_mul geometric_arithmetic_inputs lie_and_local_inputs (height_consequence ⟨⟩) (linear_input_of_heights ⟨⟩) (auxiliary_lie_input ⟨⟩) GrowthBounds.smul_up_eq_self hNInput uniformThetaBounds_holds lieEquationEstimate_holds algebraic_height_properties) (up hAtX 16 911) hProjSpec
  have hHeightBoundAlg := hJT (BoundedDatumAssembly.main_statement_of_inputs2 geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs (linear_input_of_heights ⟨⟩) hDist8_2.good hFamilyEight.alg (fa 8 le_rfl)) (up hAtX 16 920) (up hs 16 920)
  have fac : AtIteratedScale 16 921 (embeddingFactorizationBound · S) := fun F g l => (hHeightBoundAlg F g l).2
  have mk := intStep (X := (TenVarPoly · S)) (Y := (GaloisConjugateCompat · S)) (fun _ g p => ThetaConjugacy.flip_conjugacy_enlarged_bound g p.nm geometric_arithmetic_inputs auxiliary_generator_inputs hDist8_2.good) hAtX
  have rel := hJT (T.main_of_finiteness_inputs geometric_arithmetic_inputs lie_and_local_inputs (linear_input_of_heights ⟨⟩) hDist8_2.good (MixedShimura2.C.bounded_model_existence_holds geometric_arithmetic_inputs.G geometric_arithmetic_inputs.l geometric_arithmetic_inputs.b.hB1 geometric_arithmetic_inputs.b.hMLeB2 geometric_arithmetic_inputs.b.hDepth8) hBaseInput (fa 8 le_rfl))
    (up hAtX 16 920) (hAnalytic2 (up pd 16 920) (up hs 16 920))
  have hLowerStep : AtIteratedScale 18 0 (FieldExtensionHeightGap · S) := lo (m := 17) (i := 920) monotone_subdatum_bound 0 1 (fun F _ (p : _ ∧ _ ∧ _ ∧ _) =>
    MatrixPresentation.main_of_level_alternative geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs (ZilberPinkAssembly2.paired_row_from_product ⟨⟩) o.t2 o.zilber_pink_of_orthogonal_to_both PureShimuraBounds2.Ackermann2.PolynomialGrowthEstimates.uniform_integral_vector_bound hFInput F S p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hAnalytic2 (up hAtX 17 920) (hAnalytic2 (up x.logDetDefect 17 920) (hAnalytic2 (up hIntStepR 17 920) (up sz 17 920))))
  have hIntStepConj := intStep (Y := (LiftedSourceBounds · S)) (fun F g (p : TenVarPoly F S ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) => Bridge.adjoint_separation_assembly geometric_arithmetic_inputs auxiliary_generator_inputs auxiliary_generator_inputs.conj (linear_input_of_heights ⟨⟩) kerFixedField
    (HeightInputs3.main_height_assembly algebraic_height_properties defectIdeal kerFixedField) hDist8_2.good hFamilyEight.alg hFamilyEight.hLevelEight (MixedShimura2.Special2.conjugate_count_bound_holds geometric_arithmetic_inputs.G geometric_arithmetic_inputs.l geometric_arithmetic_inputs.b uniformThetaBounds_holds) combined_hypotheses.hb combined_hypotheses.radius2 g p.1.nm p.2.1 p.2.2.1
    p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) (hAnalytic2 (up hAtX 18 930) (hAnalytic2 (up mk 18 930) (hAnalytic2 (up hIntStepZ 18 930) (hAnalytic2 (up hHeightBound 18 930)
    (hAnalytic2 (up hIntStepR 18 930) (hAnalytic2 (up sz 18 930) (up hLowerStep 18 930)))))))
  have hHeightMod := hJT (RelationInput.assemble_relation_input_bundle geometric_arithmetic_inputs lie_and_local_inputs kerFixedField (BundledAxiomProjections.mixed_arithmetic_ext ⟨⟩) uniformThetaBounds_holds heightLieStatement_holds) (up hAtX 16 901) mk
  have hHeightNine := hJT (descent_tree_of_inputs geometric_arithmetic_inputs lie_and_local_inputs auxiliary_generator_inputs o.consequence_of_common_and_shared (heights_statement ⟨⟩) (height_consequence ⟨⟩) (linear_input_of_heights ⟨⟩) (linear_height_consequence ⟨⟩) (model_state_input ⟨⟩) (parameter_conjugation_input ⟨⟩) hFamilyNine.mod hFamilyNine.rel hFamilyNine.lie_domain_cover_of_algebraicity hFamilyNine.alg hDist9_2.alg
    (fun _ _ => MixedCoordinateModels.residue_zero_iff_exists_nsmul) exists_int_lift_of_reduction) (up hAtX 18 931) (hAnalytic2 (up pd 18 931) (hAnalytic2 (up mk 18 931) (hAnalytic2 (up growth_statement_of_inputs 18 931) (hAnalytic2 (up coefficient_reduction_iter 18 931)
    (hAnalytic2 (up iterated_bound_holds2 18 931) (hAnalytic2 (up rel 18 931) (hAnalytic2 (up fac 18 931) hIntStepConj)))))))
  have zp : AtIteratedScale 19 1 (LiftedFinitenessCount · S) := lo (m := 18) (i := 932) (parameter_poly_bound_mono geometric_arithmetic_inputs.h0) 1 1 (fun F g (p : _ ∧ _ ∧ _ ∧ _ ∧ _) =>
    parameter_bound_factorial_smul geometric_arithmetic_inputs.h0 (linear_input_of_heights ⟨⟩) (auxiliary_linear_input ⟨⟩) point2 ShimuraComponentBounds.J.exists_galois_lift (ZilberPink3.A.all GrowthBounds.smul_up_eq_self (BundledAxiomProjections.box_aux_index_ext ⟨⟩)) g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (hAnalytic2 (up fac 18 932) (hAnalytic2 (up hHeightBound 18 932) (hAnalytic2 (up deg 18 932) (hAnalytic2 (up hHeightMod 18 932) hHeightNine))))
  have hHeightBase := hJT (SpecialSubvarietyBounds.main_estimate_of_inputs geometric_arithmetic_inputs lie_and_local_inputs GrowthBounds.smul_up_eq_self (ZilberPinkAssembly2.finitely_generated_from_family ⟨⟩) (linear_input_of_heights ⟨⟩) (derived_linear_input ⟨⟩) theta_base_compat closedness_statement (fa 9 (by decide)) algebraic_height_properties PureShimuraBounds2.B.HeightLinearAlgebra.exists_generalized_inverse_of_bounded_height hBaseInput siegel_tests_exist
    (IsProductDecomp.sum_inclusion_projection PureShimuraBounds2.B.HeightLinearAlgebra.exists_generalized_inverse_of_bounded_height) (IsProductDecomp.main_of_inputs9 geometric_arithmetic_inputs lie_and_local_inputs (structural_identity ⟨⟩) galois_equivariant_theta_ratios) homogeneous_separation sector_and_auxiliary_inputs) (up hAtX 16 920) (hAnalytic2 (up x.model_bound_of_growth_and_coordinates 16 920) (up deg 16 920))
  exact ⟨hAnalytic2 (up fac 19 930) (hAnalytic2 (up hs 19 930) (up zp 19 930)), up hHeightBase 19 930⟩
end ShimuraComponentBounds.J
