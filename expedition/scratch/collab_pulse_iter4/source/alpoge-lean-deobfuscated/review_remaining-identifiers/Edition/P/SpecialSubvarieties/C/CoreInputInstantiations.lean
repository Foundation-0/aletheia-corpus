/- Reading edition
Constructs level-one frame data, checks theta compatibility and proves
homogeneous separation. Given rigidity of torsion reduction, uses height and
linear algebra estimates to deduce bounds for faithful actions on components.
-/

import P.SpecialSubvarieties.P.ProductEmbeddingInstances
import P.SpecialSubvarieties.F.FrameMonotonicityLemmas
import P.SpecialSubvarieties.Z.ZilberPinkFinalInstantiation
import P.SpecialSubvarieties.A.ArithmeticActionAndRationalPeriods
import P.SpecialSubvarieties.I.IteratedDatumBoundTransfers
import P.SpecialSubvarieties.E.EmbeddingSizeMonotonicity
import P.SpecialSubvarieties.I.IntegralAdjointRefinement
import P.SpecialSubvarieties.C.ChoiceBoundFinalAssembly
import P.SpecialSubvarieties.G.GrowthBranchFinalAssembly
import P.SpecialSubvarieties.L.LinearPullbackTransfer
import P.SpecialSubvarieties.M.ModularFormGrowthBounds
import P.SpecialSubvarieties.G.GaloisThetaRatioDeterminants
import P.SpecialSubvarieties.J.JointHermitianProductEmbedding
import P.SpecialPoints.M.MainTheoremFinalAssembly
import P.SpecialPoints.E.EffectiveDomainPointBounds
import P.SpecialPoints.G.GeneralCongruenceLiftAndRigidity

set_option autoImplicit false
namespace ShimuraComponentBounds.J
open PureShimura2 MixedShimura3 MixedShimura3.ZilberPinkAssembly
open PureShimuraBounds2 (MonotoneWithAckermannLowerBound hxPolar)
open PureShimuraBounds2.K.everyAtom ZilberPink3.J
theorem main_reduction : AtIteratedScale 6 1 ExpansionContextExists2 := fun _ g _ => DomainPointBounds.main_reduction g auxiliary_generator_inputs.pd (BundledAxiomProjections.coeff_norm_holds ⟨⟩) (BundledAxiomProjections.local_uniformization2 ⟨⟩) InputAssembly.domain_points_have_hermitian_lifts InputAssembly.jet_block_map_eq_top
theorem bounded_factorization_frame : AtIteratedScale 6 2 boundedFactorizationOnMinimalSpaces := intStep (i := 1) (fun _ g (p : _ ∧ _) => E.embedding_bounds_exist geometric_arithmetic_inputs g p.1 p.2) (hAnalytic2 (fun _ g _ => PureShimuraBounds2.ValuationMatrixBounds.DomainPointBounds.hyPos g) main_reduction)
theorem theta_base_compat : RationalPeriodMapAtLevel := SubvarietyBasicProperties.theta_base_compat geometric_arithmetic_inputs (MixedCoordinateModels.ZilberPinkAssembly.smul_up_eq_self (by decide))
theorem analytic_frame_coordinates : HermitianTransfer.AnalyticFrameCoordinates := HermitianTransfer.AnalyticFrames.left_supplement_of_base InputAssembly.domain_points_have_hermitian_lifts InputAssembly.jet_block_map_eq_top
theorem galois_equivariant_theta_ratios : IsProductDecomp.GaloisEquivThetaRatios := IsProductDecomp.norm2 geometric_arithmetic_inputs lie_and_local_inputs (structural_identity ⟨⟩)
theorem siegel_tests_exist : IsProductDecomp.SiegelTestsExist := IsProductDecomp.toPaired geometric_arithmetic_inputs uniformThetaBounds_holds PureShimura2.SubdataAndModularForms.T.level_structure_assembly
theorem homogeneous_separation : IsProductDecomp.HomogeneousSeparation := IsProductDecomp.eq_of_points geometric_arithmetic_inputs lie_and_local_inputs (structural_identity ⟨⟩) (denominator_companion ⟨⟩) (base_denominator_consequence ⟨⟩) galois_equivariant_theta_ratios
theorem component_bounds_of_torsion_reduction_rigidity (sep : IsProductDecomp.TorsionReductionRigidity) : FaithfulActionComponentBoundsForm := by
  have li := PureShimuraBounds2.B.HeightLinearAlgebra.exists_generalized_inverse_of_bounded_height
  have hBLi := PureShimuraBounds2.B.convex_on li
  have sp := PureShimuraBounds2.B.HeightLinearAlgebra.main_statement_of_component_inputs li
  have hRBound := PureShimura2.SubdataAndModularForms.R.transfer_statement PureShimuraBounds2.B.J.side_family_kernel_input PureShimura2.SubdataAndModularForms.complex_structure_algebraic_bound
  have hAssembly := PureShimuraBounds2.B.TorsionRigidity.torsion_rigidity_chain (ZilberPinkAssembly3.coeff_norm_holds ⟨⟩) (ZilberPinkAssembly3.prelim_auxiliary_hypothesis ⟨⟩) (ZilberPinkAssembly3.atypical_estimates ⟨⟩) (ZilberPinkAssembly3.local_uniformization2 ⟨⟩) (ZilberPinkAssembly3.polynomial_perturbation_bounds2 ⟨⟩) (ZilberPinkAssembly3.block_lie_products ⟨⟩) (ZilberPinkAssembly3.lie_domain_transport_by_iso ⟨⟩) InputAssembly.domain_points_have_hermitian_lifts InputAssembly.jet_block_map_eq_top li
    (PureShimuraBounds2.B.TorsionRigidity.den (ZilberPinkAssembly3.coeff_norm_holds ⟨⟩) (ZilberPinkAssembly3.local_uniformization2 ⟨⟩) (ZilberPinkAssembly3.block_lie_products ⟨⟩) (Siegel2.ThetaAndLieBounds.lie_size_exponent_bound (ZilberPinkAssembly3.polynomial_perturbation_bounds2 ⟨⟩) Siegel2.explicit_projection_entry_bound)) Siegel2.explicit_projection_entry_bound
  have cast_val_of_dvd : AtIteratedScale 6 1 PeriodRepresentationOfChartBounds := fun _ g _ => E.cast_val_of_dvd geometric_arithmetic_inputs g
  have choice_bound_of_congruence_lift : AtIteratedScale 6 1 ThetaSubgroupExists := fun F g _ => choices.choice_bound_assembled geometric_arithmetic_inputs lie_and_local_inputs InputAssembly.domain_points_have_hermitian_lifts matrixBlock uniformThetaBounds_holds hDist9_2.good algebraic_height_properties hBLi (PureShimuraBounds2.B.IndexBound.defectIdeal Siegel2.explicit_reduced_metric_bounds Siegel2.explicit_integer_entry_trace_bound)
    PureShimura2.SubdataAndModularForms.T.level_structure_assembly hAssembly F g
  have g := PureShimuraBounds2.J.ground_base_scale (m := 6) le_rfl
  have g2 := PureShimuraBounds2.J.ground_iterated_scale g 2
  obtain ⟨a, b, c⟩ := hAnalytic2 bounded_factorization_frame (hAnalytic2 (up cast_val_of_dvd 6 2) (up choice_bound_of_congruence_lift 6 2)) _ g le_rfl
  exact final_of_growth_inputs hom_isSaturated _ g2 (fun R r => (PureShimuraBounds2.J.fin (by decide) (by decide) R r).trans (ack_mono_left R (by decide))) a b c
    (IsProductDecomp.subgroup_bound_of_coset_cover geometric_arithmetic_inputs lie_and_local_inputs (structural_identity ⟨⟩) galois_equivariant_theta_ratios uniformThetaBounds_holds li hBLi sp hRBound PureShimura2.SubdataAndModularForms.T.level_structure_assembly _ g2)
    (IsProductDecomp.LinearPullbackTransfer.second_branch_reduction_holds geometric_arithmetic_inputs lie_and_local_inputs GrowthBounds.smul_up_eq_self (joint_conjugation_input ⟨⟩) (linear_input_of_heights ⟨⟩) theta_base_compat (MixedShimura2.periodMatrix3.ActiveKeysBounded.integralMatrixAction geometric_arithmetic_inputs.G geometric_arithmetic_inputs.l geometric_arithmetic_inputs.k geometric_arithmetic_inputs.b uniformThetaBounds_holds hWeight4.alg hPowLe15.pair) (countingCurve_statement_holds countingToAnalyticCurve_holds) analytic_frame_coordinates
      siegel_tests_exist (IsProductDecomp.filteredWindow lie_and_local_inputs.lv uniformThetaBounds_holds hBLi sp hRBound PureShimura2.SubdataAndModularForms.T.level_structure_assembly) (IsProductDecomp.sum_inclusion_projection li) homogeneous_separation sep
      (IsProductDecomp.poly7.admissible_extension_exists (BundledAxiomProjections.coeff_norm_holds ⟨⟩) (BundledAxiomProjections.local_uniformization2 ⟨⟩) geometric_arithmetic_inputs.l.hMFourth InputAssembly.domain_points_have_hermitian_lifts algebraic_height_properties) _ g2)
end ShimuraComponentBounds.J
