/- Reading edition
Combines height, Lie, basis, projection and subspace inputs with ℓ-adic span containment
to derive two rank and reduction statements.
-/

import P.PureShimura.S.SemiconjugacyAndSpectrumBounds
import P.PureShimura.C.CommutationBaseChangeAndLogBounds
import P.PureShimura.I.IntegralityDenominatorsAndConjugation
import P.PureShimura.F.FieldCompositumAndIntertwining
import P.PureShimura.C.ChartAnalyticityAssembly
import P.PureShimura.N.NilpotentExponentialPadicBounds
import P.PureShimura.P.PrimePowerTransferOfGaloisElements
import P.PureShimura.T.TopLevelAssemblyOfInputs
import P.PureShimura.G.GaloisClosureAndFixingSubgroups
import P.PureShimura.N.NumberFieldIndexAndUnramifiedFixing
import P.PureShimura.P.PadicEmbeddingsAndRootConjugacy
import P.PureShimura.P.PadicMatrixCauchyLimits
import P.PureShimura.I.IntegralityFromValuationBounds
import P.PureShimura.T.TorsionFreeSpectraOfCongruentMatrices
import P.PureShimura.P.PolynomialNonvanishingViaTensorPowers
import P.PureShimura.P.PadicLieBracketApproximation
import P.PureShimura.P.PadicGaloisRepresentationFromCongruences
import P.PureShimura.S.SemisimpleIntegralMinimalPolynomials
import P.PureShimura.I.IntegralProjectionsAndHeightEstimates
import P.PureShimura.S.SeparableCommutingGenerators
import P.PureShimura.S.SimpleIdealProjectionIdempotents
import P.PureShimura.R.RegularElementRankInvariance
import P.PureShimura.S.SeparableProjectionContractionAssembly
import P.PureShimura.L.LevelThreeRigidityAndCommutants
import P.PureShimura.C.CentralizerExtensionAndDenominatorBounds
import P.PureShimura.W.WeylGroupFinitenessForLieBlocks
import P.PureShimura.I.IdempotentCommutingMatrixGroups
import P.PureShimura.I.IntegerGradingProjectorCalculus
import P.PureShimura.C.CentralizerSpansAndKillingDuality
import P.PureShimura.R.RootDecompositionProjectorIntegrality
import P.PureShimura.P.PadicExponentialAndSmallAutomorphisms
import P.PureShimura.P.PadicIntegralMatricesAndNilpotentBrackets
import P.PureShimura.S.SpectrumCardinalityBounds
import P.PureShimura.P.PadicLogarithmOfAutomorphisms
import P.PureShimura.I.IdealDivisorCountsAndUnitModulus
import P.PureShimura.E.ExponentBoundAndThreeAdicNormalSubgroup

set_option autoImplicit false
namespace PureShimura2.GeometricPointStabilizers.everyAtom
open EffectiveLieBound
theorem rank_and_reduction_of_inputs (_ : F.CanonicalHeights2) (_ : F.SpecialLieStructure) (_ : F.MinimalLieDomainProperties) (_ : F.LieDomainTransportByIsomorphism) (_ : AdaptedPolynomialBasis) (_ : QuadraticProjectionBound) (_ : LinearGroup.BlockStatementFamily) (p : PadicFrobeniusLift.CoordinateDenominatorBound) (d : Siegel2.uniformHeightOrSubspace.FieldEnlargementBound) (r : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound)
    {S : Scheme2} (x : Ext S) (_ : LAdicLieSpanContains S) (_ : TorusDecompositionFacts) : hSizeBound8 S ∧ SubdomainIdempotentDecomposition S := by
  have := x.ar.2.2.1
  have := number_field_galois_facts; have := B.derivation_eq_fderiv_chart; have := B.main_step_holds; have := discrete_value_height_bounds_holds; have := unipotent_criterion_holds; have := weighted_simplex_statement; have := galois_rep_exists
  have := primitiveIdempotents_holds; have := tangent_rank_well_defined; have := wellFormed_holds; have := A.centralizer_conjugation_statement; have := A.subspace_conjugation_statement; have := A.auxiliary_bound_of_function_estimate; have := A.nilpotent_bracket_of_nonabelian; have := CentralizersAndDiscriminants.estimates_of_bounded_fibers
  have := CentralizersAndDiscriminants.root_system_of_toral; have := HasBoundedProjectiveCoords.spectrumCard; have := HasBoundedProjectiveCoords.spectrumCard_bound_of_tangent_limit; have := padic_logVector_properties; have := PadicLevelBounds.HasBoundedProjectiveCoords.main_statement_of_inputs4; have := PadicLevelBounds.HasBoundedProjectiveCoords.evalRight; have := E.dual_apply_sum_mul_eval; have := heights_statement_holds2
  have c : E.BoundedFrobeniusPrime → EffectiveBoundStatement := fun c => translate_zero_propagation_of_inputs c p d r
  have : E.BoundedFrobeniusPrime → LocalGaloisTwistExistence := fun h => AuxiliaryBounds.level_input_of_grading wellFormed_holds (c h) number_field_galois_facts B.derivation_eq_fderiv_chart
  have : BoundedIndexNonvanishingSubgroup := by apply polynomialNonvanishing_of_unipotent <;> with_reducible assumption
  have : BoundedDiagonalTorsion := by apply DiagonalTorsionFromInverse <;> with_reducible assumption
  have : PrimeToPTorsionGeneration := by apply GenerationFromBlock <;> with_reducible assumption
  have : CentralizerSeparabilityBound := by apply CentralizersAndDiscriminants.main_of_bounds <;> with_reducible assumption
  have : FixesCombinedOffsets := by apply TransferLemmas.periodPoint2 <;> with_reducible assumption
  have : EffectiveLieBound.BoundedSymplecticDiagonalization := by apply CentralizersAndDiscriminants.exists_iterated_contraction <;> with_reducible assumption
  have : GenericElementIsStrip := by apply CentralizersAndDiscriminants.kernel_split_of_minimal <;> with_reducible assumption
  have : StripCentralizerStructure := by apply CentralizersAndDiscriminants.centralizer_split_of_minimal <;> with_reducible assumption
  have : BoundedInvariantProjector := by apply CentralizersAndDiscriminants.consequence_of_common_and_shared <;> with_reducible assumption
  have : GaloisTwistNormalization := by apply PrimePowerGaloisDescent.finiteness_of_wellFormed <;> with_reducible assumption
  have : UnipotentConjugationSeparation := by apply IsCheapDecodable.projection_conj_bound_of_inputs <;> with_reducible assumption
  have : Ext S → TopElementMaximizesSpectrum S := by apply B.extension_of_inputs <;> with_reducible assumption
  have : ExtImpliesSplitPrimes S := by apply B.main_statement_of_inputs4 <;> with_reducible assumption
  have : ExtImpliesIdempotentBounds S := by apply B.assembled_statement_of_inputs <;> with_reducible assumption
  have : ExtImpliesLocalDataBounds S := by apply SubstitutionDerivativeSystem.main_theorem8 <;> with_reducible assumption
  have : ChartAnalyticityImplication S := by apply IsCheapDecodable.relfinrank_bounds_of_orbit_card <;> with_reducible assumption
  have : ZetaZerosReduction S := by apply PrimePowerGaloisDescent.main_of_inputs5 <;> with_reducible assumption
  have : FieldEnlargementReduction S := by apply PrimePowerGaloisDescent.evalRight <;> with_reducible assumption
  have : UniformPeriodBoundReduction S := by apply SubstitutionDerivativeSystem.outputMatrix <;> with_reducible assumption
  have : EffectiveLieBound.MainImplication7 S := by apply SubstitutionDerivativeSystem.trace_duality_and_real_span <;> with_reducible assumption
  have : EffectiveLieBound.SecondAssemblyReduction S := by apply SubstitutionDerivativeSystem.rank_and_reduction_of_inputs <;> with_reducible assumption
  apply baseChange_of_component_inputs S <;> with_reducible assumption
end PureShimura2.GeometricPointStabilizers.everyAtom
