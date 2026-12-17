/- Reading edition
Combines imported product structure, comparison and key vanishing inputs to derive mask
assignment statements and effective mixed and Jacobi optimal bounds.
-/

import P.SpecialSubvarieties.Z.ZilberPinkMainAssembly
import P.MixedShimura.T.TowerCountingAndKeyAssembly
import P.MixedShimura.C.ComplexOptimalBoundsAssembly
import P.MixedShimura.F.FieldsOfDefinitionAndCountability
import P.MixedShimura.C.CoordinateDependenceAndPolynomialCounts
import P.MixedShimura.P.ProductsStayInSiegelDomain
import P.MixedShimura.P.ProductPeriodsAndBlockLieAlgebras
import P.MixedShimura.L.LieDimensionMonotonicity

set_option autoImplicit false

namespace ZilberPink3.J
open Siegel2 BundledAxiomProjections

theorem matrixBlock : MixedShimura2.periodMatrix3.CoordinateProductAndLevelCompatibility := MixedShimura2.periodMatrix3.product_structure_proof (optimal_infinitesimal_action_minors ⟨⟩)
theorem maskAssignment_comparison : MixedShimura2.periodMatrix3.TranscendenceDegreeCompatibility := MixedShimura2.periodMatrix3.ActiveKeysBounded.maskAssignment_comparison (optimal_assembled_bundle ⟨⟩) (optimal_theta_assembly ⟨⟩) (optimal_minor_assembly ⟨⟩) matrixBlock
theorem low : MixedShimura2.periodMatrix3.DuplicationModelHeightLowerBound :=
  MixedShimura2.periodMatrix3.ActiveKeysBounded.low (optimal_assembled_bundle ⟨⟩) (optimal_lie_block_assembly ⟨⟩) (optimal_theta_assembly ⟨⟩) (optimal_minor_assembly ⟨⟩) matrixBlock (MixedShimura2.periodMatrix3.product_lemma_of_toolkit (optimal_lie_block_assembly ⟨⟩)) maskAssignment_comparison

theorem maskAssignment_key_statement (o : CombinedHypotheses) (k : MixedShimura2.periodMatrix3.KeyVanishingStatement) : MixedShimura2.periodMatrix3.TrivialUnipotentOptimal :=
  MixedShimura2.periodMatrix3.maskAssignment_key_statement (optimal_lie_block_assembly ⟨⟩) (optimal_minor_assembly ⟨⟩) (G.homogeneousHeight_holds hDist9_2.alg o.size)
    (MixedShimura2.periodMatrix3.ActiveKeysBounded.integralMatrixAction (optimal_assembled_bundle ⟨⟩) (optimal_lie_block_assembly ⟨⟩) (optimal_theta_assembly ⟨⟩) (optimal_minor_assembly ⟨⟩) uniformThetaBounds_holds hWeight4.alg hPowLe15.pair) o.polynomial_cut_statement_holds (countingCurve_statement_holds o.left_independent_input_proof)
    (lifted_finiteness_count_of_combined_hypotheses o) (MixedShimura2.periodMatrix3.hFixedPair (optimal_lie_block_assembly ⟨⟩) (optimal_minor_assembly ⟨⟩) FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.two_pow_mono) k
    (MixedShimura2.periodMatrix3.derive_level_vanishing_bound GrowthBounds.smul_up_eq_self (coeff_norm_holds ⟨⟩) (optimal_lie_block_assembly ⟨⟩) (optimal_defining_matrix_height ⟨⟩))

theorem uniform_of_explicit_tower_bounds (o : CombinedHypotheses) (k : MixedShimura2.periodMatrix3.KeyVanishingStatement) : ComplexMixedOptimalBounds ∧ ComplexJacobiOptimalBounds :=
  MixedShimura2.ProjectiveTransfer.pass (optimal_assembled_bundle ⟨⟩) (optimal_lie_block_assembly ⟨⟩) (optimal_theta_assembly ⟨⟩) (optimal_minor_assembly ⟨⟩) (optimal_composite_extension ⟨⟩) uniformThetaBounds_holds hWeight4.alg hWeight4.hKappaInput
    (maskAssignment_key_statement o k)

end ZilberPink3.J
