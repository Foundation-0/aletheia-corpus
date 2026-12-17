/- Reading edition
Assembles top-level consequences from imported modules. It derives statements from product
embeddings, optimal descent bounds, and a growth function bounded by an Ackermann function
satisfying five uniform inputs.
-/

import P.Shimura.M.MixedShimuraZilberPinkAssembly
import P.SpecialSubvarieties.K.KeyVanishingAndOptimalBounds
import P.SpecialPoints.V.VanishingIdealGeneratorBounds
import P.SpecialPoints.B.BoundedDomainPowersAndArithmeticInputs
import P.SpecialPoints.B.BlockDiagonalProjectionConstruction
import P.SpecialPoints.R.RationalMatrixHeightBounds
import P.SpecialSubvarieties.C.ClosedFibersAndSchemeAssembly
import P.SpecialSubvarieties.C.CombinedGeometricLevelInputs
import P.SpecialSubvarieties.E.EventualArithmeticDatumBounds
import P.SpecialSubvarieties.P.ProductReductionAssembly
import P.SpecialSubvarieties.R.ReindexedProductCompatibility
import P.SpecialSubvarieties.V.VanishingIntegerPolynomialsOnProducts
import P.Shimura.B.BoundedFormsAndSubgroupDescent
import P.SpecialSubvarieties.H.HermitianDomainOrbitClosedness
import P.SpecialSubvarieties.B.BottomLieSubalgebraSpecialCase
import P.SpecialSubvarieties.A.AckermannBoundsForComponentEstimates
import P.SpecialSubvarieties.A.AffineWeightedSystemsAndLifting
import P.SpecialSubvarieties.C.ComplexityTransfersAndAckermannIterates

set_option autoImplicit false
namespace ShimuraComponentBounds.J
open PureShimura2 MixedShimura3 MixedShimura3.ZilberPinkAssembly
theorem change_support_weight_bound : KeyVanishingStatement := BoxCombinatorics.keyVanishing geometric_arithmetic_inputs.G GrowthBounds.smul_up_eq_self ZilberPink3.K.hRelation3 (ZilberPinkAssembly3.frobenius_degree_input ⟨⟩) Siegel2.FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.two_pow_mono
theorem statement_of_product_embedding (t : ProductClosedTransfer) : ProductOptimalTransfer := B.product_reduction_assembly geometric_arithmetic_inputs lie_and_local_inputs GrowthBounds.smul_up_eq_self (height_consequence ⟨⟩) (linear_input_of_heights ⟨⟩) (B.matrixBlock geometric_arithmetic_inputs lie_and_local_inputs (heights_statement ⟨⟩)) t
theorem main_theorem11 : RationalPeriodMapEventually := OptimalSubvarietyBounds.main_theorem11 geometric_arithmetic_inputs lie_and_local_inputs (heights_statement ⟨⟩) (model_compatibility ⟨⟩) (height_reduction_result ⟨⟩)
theorem descent_of_optimal_bound : ComponentBoundsFromGrowth := FinitenessStatement.descent_of_optimal_bound GrowthBounds.smul_up_eq_self (product_coefficient_result ⟨⟩)
theorem closedness_statement : GrowthDataFromUniform := FinitenessStatement.closedness_statement geometric_arithmetic_inputs (height_consequence ⟨⟩) (linear_input_of_heights ⟨⟩) (derived_linear_input ⟨⟩)
theorem finiteIndex : ComponentBoundsTransfer := stepIndex geometric_arithmetic_inputs lie_and_local_inputs (base_structure_input ⟨⟩) (projective_variety_input ⟨⟩) (combined_lie_result ⟨⟩) (structural_identity ⟨⟩) (product_coefficient_result ⟨⟩) (combined_structure_result ⟨⟩)
theorem point2 : MixedArithmeticStatement := P.point2 geometric_arithmetic_inputs.G geometric_arithmetic_inputs.k geometric_arithmetic_inputs.h0 ZilberPink3.K.hRelation3 ZilberPink3.K.first_joint_of_inputs (HeightInputs3.main_height_assembly PureShimuraBounds2.K.everyAtom.algebraic_height_properties PureShimuraBounds2.K.everyAtom.defectIdeal PureShimuraBounds2.K.everyAtom.kerFixedField)
theorem exists_galois_lift : FinitenessFromHeightBounds := P.exists_galois_lift geometric_arithmetic_inputs.G geometric_arithmetic_inputs.h0
theorem wiring_construction : PureShimuraBounds2.B.BoundedPeriodRepresentationWithKillingTrace := PureShimuraBounds2.B.wiring_construction InputAssembly.jet_block_map_eq_top PureShimuraBounds2.B.HeightLinearAlgebra.exists_generalized_inverse_of_bounded_height (PureShimuraBounds2.B.HeightLinearAlgebra.main_statement_of_component_inputs PureShimuraBounds2.B.HeightLinearAlgebra.exists_generalized_inverse_of_bounded_height)
theorem uniform_of_explicit_tower_bounds (t : ProductClosedTransfer) (s : ComponentBoundsDescend) (d : UniformBoundsExist) (h : ∃ S, uniformKernelLevelBound S) : QualitativeComponentBoundsForm := h.elim fun S e =>
  OptimalSubvarietyBounds.arithmetic_result_of_auxiliary_inputs lie_and_local_inputs.base (base_structure_input ⟨⟩) (projective_variety_input ⟨⟩) main_theorem11 descent_of_optimal_bound closedness_statement s finiteIndex d S (OptimalSubvarietyBounds.scheme_conclusion_of_branch_inputs geometric_arithmetic_inputs lie_and_local_inputs (height_consequence ⟨⟩) (linear_input_of_heights ⟨⟩) (joint_conjugation_input ⟨⟩) GrowthBounds.smul_up_eq_self
    (ZilberPinkAssembly3.frobenius_degree_input ⟨⟩) PureShimuraBounds2.U.scale2 t main_theorem11 (statement_of_product_embedding t) change_support_weight_bound S (combined_result_of_parameter ⟨⟩ S e))
theorem final_of_growth_inputs (s : ComponentBoundsDescend) (F : ℕ → ℕ) (g : PureShimuraBounds2.MonotoneWithAckermannLowerBound F) (l : ∀ R, PureShimuraBounds2.ScaleAtLeast65536 R → F R ≤ ack 11 R) :
    boundedFactorizationOnMinimalSpaces F → PeriodRepresentationOfChartBounds F → ThetaSubgroupExists F → ThetaUpperBounds F → ThetaLowerBounds F → FaithfulActionComponentBoundsForm :=
  Approx4.component_bounds_of_geometric_inputs geometric_arithmetic_inputs ZilberPink3.J.uniformThetaBounds_holds ZilberPink3.J.hWeight4.alg InputAssembly.jet_block_map_eq_top PureShimuraBounds2.K.everyAtom.algebraic_height_properties descent_of_optimal_bound s finiteIndex wiring_construction (ZilberPink3.J.maskAssignment_key_statement ZilberPink3.J.combined_hypotheses ZilberPink3.J.change_support_weight_bound) F g l
end ShimuraComponentBounds.J
