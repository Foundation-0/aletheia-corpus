/- Reading edition
Instantiates the framework conditions with concrete inputs and derives the level
properties for levels at least six, seven and eight, yielding the final statements.
-/

import P.SpecialSubvarieties.Z.ZilberPinkLevelInduction
import P.Shimura.M.MixedShimuraZilberPinkAssembly
import P.SpecialSubvarieties.R.RadiusStatementAssembly
import P.SpecialSubvarieties.U.UniformOrbitBoundAssembly
import P.SpecialSubvarieties.P.PolynomialCutAndIndependence
import P.SpecialSubvarieties.H.HeightBoundAssembly

set_option autoImplicit false
namespace MixedCoordinateModels.ZilberPinkAssembly
open PureShimura2 MixedShimura3 MixedShimura3.ZilberPinkAssembly
theorem stageCost : modularRelationBound :=
  ⟨geometric_arithmetic_inputs, lie_and_local_inputs, auxiliary_generator_inputs, BundledAxiomProjections.derived_analytic_input ⟨⟩, BundledAxiomProjections.lambda_bounds_hold ⟨⟩, BundledAxiomProjections.analytic_uniformization_conjugation ⟨⟩, HermitianTransfer.AnalyticFrames.left_supplement_of_base InputAssembly.domain_points_have_hermitian_lifts InputAssembly.jet_block_map_eq_top, o.en, A.indexEmbed lie_and_local_inputs, LocalUniformization.anchor geometric_arithmetic_inputs,
    A.product_chart_input_holds geometric_arithmetic_inputs lie_and_local_inputs, heights_statement ⟨⟩, height_consequence ⟨⟩, linear_input_of_heights ⟨⟩, lie_input_of_heights ⟨⟩, auxiliary_lie_input ⟨⟩, base_linear_height_input ⟨⟩, lie_input_of_height_consequence ⟨⟩, conjugation_height_input ⟨⟩, auxiliary_linear_input ⟨⟩, auxiliary_height_input ⟨⟩, parameter_conjugation_input ⟨⟩,
    linear_height_consequence ⟨⟩, model_state_input ⟨⟩, eq_zero_of_zsmul_eq_zero2 ⟨⟩, linear_lie_consequence ⟨⟩, joint_conjugation_input ⟨⟩, joint_height_input ⟨⟩, base_joint_input ⟨⟩, derived_linear_input ⟨⟩, structural_identity ⟨⟩, product_coefficient_result ⟨⟩, denominator_input ⟨⟩, denominator_companion ⟨⟩,
    base_denominator_consequence ⟨⟩, congruence_relation_input ⟨⟩⟩
theorem smul_up_eq_self {k : ℕ} (hk : 6 ≤ k) : IsTrivialOn k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have f := ZilberPink3.J.normalized_model_identities (n := n) (by omega)
  exact MixedCoordinateModels.smul_up_eq_self stageCost ⟨f.good, f.hKappaInput, f.pair, f.as⟩ (exists_cover2 MixedShimura2.AnalyticUniformization.jetIndex_package (BundledAxiomProjections.optimal_uniformization_ext ⟨⟩) f.good)
theorem compatibility_of_successive_data {k : ℕ} (hk : 7 ≤ k) : IsAdmissibleData2 k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact MixedCoordinateModels.compatibility_of_successive_data stageCost (smul_up_eq_self (by omega)) (smul_up_eq_self (by omega))
theorem analytic_inputs {k : ℕ} (hk : 8 ≤ k) (S : Scheme2) (e : uniformKernelLevelBound S) : PolynomialBoundOrSmallConjugate k S ∧ hasModularRealizations k S :=
  MixedCoordinateModels.analytic_inputs stageCost hk (smul_up_eq_self (by omega)) (ZilberPink3.J.radius2 ZilberPink3.J.uniform_orbit_bound_holds ZilberPink3.J.polynomial_cut_statement_holds) (ZilberPink3.J.hb ZilberPink3.J.polynomial_cut_statement_holds)
    (fun _ _ l => ZilberPink3.L.special_statement_of_combined (BundledAxiomProjections.mixed_arithmetic_ext ⟨⟩) (BundledAxiomProjections.mixed_arithmetic_final_bound ⟨⟩) ZilberPink3.J.uniformThetaBounds_holds (l.mono (by omega) le_rfl)) S
    (residue_result_of_parameter ⟨⟩ S e) (uniform_matrix_parameter_result ⟨⟩ S) (matrix_result_of_parameter ⟨⟩ S e) (o.hcLe2 S e)
end MixedCoordinateModels.ZilberPinkAssembly
