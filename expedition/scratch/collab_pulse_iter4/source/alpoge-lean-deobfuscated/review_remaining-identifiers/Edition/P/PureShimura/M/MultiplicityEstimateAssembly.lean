/- Reading edition
Assembles the multiplicity estimate statement from previously established inputs on
finiteness, integrality and torsion bounds, and derives related analytic dimension and
separation results.
-/

import P.PureShimura.Q.QuotientDomainFromPadicLift
import P.PureShimura.T.TraceDualIntegralityOfDividedDerivatives
import P.PureShimura.I.IteratedDerivationIntegralityBounds
import P.PureShimura.G.GaloisClosureAndDerivationExtension
import P.PureShimura.C.ConjugateCoefficientNormEstimates
import P.PureShimura.T.TwistedDerivativeCommutationAndOrderBounds
import P.PureShimura.B.BoxStabilityForTwistedDerivatives
import P.PureShimura.H.HeightBoundsAndRationalLinearAlgebra
import P.PureShimura.M.MultiplicityDegreeReductionLemma
import P.PureShimura.I.IteratedDerivativeVanishingOrder
import P.PureShimura.W.WronskianDerivationsOnGradedForms
import P.PureShimura.V.VanishingOrderLemmasAndSchemeAssembly
import P.PureShimura.T.TaggedRankFromGrowthAndNewtonSums
import P.PureShimura.T.TangentDirectionsAndJacobianEquivariance
import P.PureShimura.I.IsogenyCongruenceConjugation
import P.PureShimura.D.DiscretenessAndCountingBounds
import P.PureShimura.S.SmallIntegralKernelVectors

set_option autoImplicit false
namespace PureShimura2.Auxiliary56.everyAtom
variable (aut : Siegel2.F.domainAutomorphismProperties) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (local_chart_from_base : HasLocalProductExpansion.LocalWeakSpecialCharts) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (small_integral_kernel_rank_bound : E.ArithmeticActionClosedSetCriterion) (selectByKeyOrder : AlgebraicIdempotentExists.modularFormSpanningBound) (S : Scheme2)

theorem multiplicity_estimate_holds : polynomialActionDataExists := A.multiplicity_estimate_holds A.integrality_holds2 A.fin degree_bound_holds3 (A.finite_rank_holds A.exists_galois_basis A.fin (G.integrality_statement_of_algebraic_closure H.hSqrtPos))
include aut cn height_bound_of_offdiag local_chart_from_base overflow_le_bucket_capacity energyBounds small_integral_kernel_rank_bound selectByKeyOrder
theorem derive_analytic_dimension_bound : analyticDimensionBound S :=
  have r := gradedModularAlgebraAxioms_holds overflow_le_bucket_capacity
  have b : ExistsGoodChart S := derivation_package_of_inputs S overflow_le_bucket_capacity section_improvement_holds
  have hTangentAux := order_ideal_axioms_hold S
  A.derive_analytic_dimension_bound A.exists_galois_basis A.integrality_holds2 multiplicity_estimate_holds (height_estimate_holds small_integral_kernel_rank_bound A.exists_galois_basis) box_stability_holds (vanishing_order_bound_holds A.exists_galois_basis vanishing_degree_reduction_statement) r b vanishing_axioms_hold hTangentAux (A.extended_group_law_consequences cn height_bound_of_offdiag r b)
    (A.span_bounded_elements_eq_top aut cn height_bound_of_offdiag r b) (A.abs2 conditional_small_point_count_holds r b vanishing_axioms_hold hTangentAux (A.jacobian_det_ne_zero_of_relations local_chart_from_base height_bound_of_offdiag overflow_le_bucket_capacity energyBounds r)) selectByKeyOrder
theorem derive_indexed_scheme_bound (h : stabilizerConclusionImplication S) (hLiftable : consequencesOfThetaComparison S) (pl : AlgebraicIdempotentExists.FaithfulEmbeddingsFromColumns) (lp : AlgebraicIdempotentExists.HeckeTranslateZeroStatement S) : GeometricPointStabilizers.indexedSchemeStabilizerBound S ∧ GeometricPointStabilizers.AuxiliaryPolynomialExists4 S :=
  have a := derive_analytic_dimension_bound aut cn height_bound_of_offdiag local_chart_from_base overflow_le_bucket_capacity energyBounds small_integral_kernel_rank_bound selectByKeyOrder S
  ⟨h hLiftable a X.isogeny_conjugation_holds vanishing_axioms_hold pl lp AlgebraicIdempotentExists.Q.weightLevelSet W.BoundedIntegralClosure.bounded_integrality_closure,
    DiscretenessAndSeparatedSets.counting_bound_holds cn height_bound_of_offdiag overflow_le_bucket_capacity S hLiftable a X.isogeny_conjugation_holds vanishing_axioms_hold pl lp AlgebraicIdempotentExists.Q.weightLevelSet W.BoundedIntegralClosure.bounded_integrality_closure (GeometricPointStabilizers.OrbitClosuresAndStabilizers.sections_ground_relation_framework cn height_bound_of_offdiag)⟩

end PureShimura2.Auxiliary56.everyAtom
