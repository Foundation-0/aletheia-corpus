/- Reading edition
Combines a large collection of structural hypotheses to prove three place and specialness
statements simultaneously, namely conjugate place bounds, maximal theta places and small
special subspaces.
-/

import P.MixedShimura.E.ExplicitExponentValuationBounds
import P.MixedShimura.E.ExplicitTowerExponentBounds
import P.MixedShimura.E.ExplicitTowerExponentAssembly
import P.MixedShimura.T.TopLevelStatementAssembly
set_option autoImplicit false
namespace MixedShimura2.Special2
open Siegel2

theorem combine_classification_and_both_cases (hBase49 : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (F : G.Frame2) (exists_singleton_norm_lower_bound : hCoordBounds) (locUnif : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (energyBounds : SubvarietyBasicProperties) (red : N.SiegelReductionBound2) (hUniformization8 : AnalyticUniformization.ActionCocycleIdentities)
    (hRecursiveBound : AnalyticUniformization.recursive_bound_spec) (aut : Siegel2.F.domainAutomorphismProperties) (h0 : GlobalSections2) (b1 : hBOne) (blockSumEmbedding : isBoundedMeasurable2) (wt : WeightedTensor) (hyPolar : ThetaTorsionAxiomsStatement) (theta_values_galois_transform : GaloisThetaActionStatement) (hSep12 : GaloisTransportOfNormalizer) (sep : ThetaFieldSeparationStatement)
    (hSpec55 : SpecializationGaloisStatement) (lim : CurveAlgebraicityStatement) (main_step : MonodromyTransportStatement) (act : ModularThetaTransformStatement) (loc : LocalValuationTransferStatement) (hLoc23 : ValuationDominationCountStatement) (k1_2 : LocalPlaceRelationStatement) (k2 : TameRamificationLevelStatement) (fr : uniformHeightOrSubspace.EmbeddingValuationEquidistribution)
    (p1 : uniformHeightOrSubspace.AlgebraicFunctionHasExpOrder) (p2 : uniformHeightOrSubspace.GenericPointWithCuspValuation) (sh : uniformHeightOrSubspace.QuotientDensityBound) (un : uniformHeightOrSubspace.UnionDensityBound) (st : FrobeniusProjectiveFiltration.vanishingCriterion) (coordWeight : uniformHeightOrSubspace.valuationTransfer) (thetaFourierTerm : uniformHeightOrSubspace.DiscreteValueAndLogHeightBounds) (exists_integral_conjugate : uniformHeightOrSubspace.CartanConjugacy)
    (height_bound_of_growth_and_placement : uniformHeightOrSubspace.TwistedOrbitSpanGenerators) (s2 : FrobeniusProjectiveFiltration.ExplicitModelWithGenerator) (horizontalPoints : FrobeniusProjectiveFiltration.ExplicitSmallValuationElement) (rel : uniformHeightOrSubspace.SmallRelationTransfer) (paired_common_condition_proof : uniformHeightOrSubspace.ExistsSmallNondividingPrime)
    (exists_uniform_linear_system_bound : SmallIntegerSolutionStatement) (ms : BoundedLiftNormalizerStatement) (bounded_lie_generators_holds : BoundedLieEquationsStatement) (gp : PrimeAvoidingLevelStatement) (htPos2 : ApproximableReductionStatement) (e1 : SegmentOutputsStatement) : ConjugatePlaceStatement ∧ MaximalThetaPlaceStatement ∧ SpecialUpToSmallSubStatement :=
  have c := K.number_field_place_statement_of_inputs s2 horizontalPoints st rel (OrbitCountingAndSpecialization.assemble_secondary_height_bound hUniformization8 l.orbitEquiv hRecursiveBound
    (G.explicit_statement_of_inputs F exists_singleton_norm_lower_bound height_bound_of_growth_and_placement gp e1 (G.explicit_unipotent_level_holds F locUnif overflow_le_bucket_capacity energyBounds red l.subvarSpec ms bounded_lie_generators_holds exists_uniform_linear_system_bound) htPos2) (K.theta_field_integrality_holds hyPolar ValuationGaloisDescent.translateWitt theta_values_galois_transform aut)
    sep hSpec55 lim main_step act fr p1 p2 sh un) (K.height_assembly hyPolar theta_values_galois_transform aut) loc coordWeight thetaFourierTerm hLoc23 wt paired_common_condition_proof
  ⟨OrbitCountingAndSpecialization.statement_from_place_inputs hBase49 l h0 c k1_2 theta_values_galois_transform hSep12 exists_integral_conjugate wt blockSumEmbedding, OrbitCountingAndSpecialization.statement_from_place_and_minors hBase49 l blockSumEmbedding c k2 wt b1, G.explicit_small_sub_special_holds F locUnif l.subvarSpec⟩

end MixedShimura2.Special2
