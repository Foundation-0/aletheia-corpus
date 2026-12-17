/- Reading edition
Combines a list of definability, Lie and uniformization inputs to derive the uniform level
bound statement.
-/

import P.PureShimura.E.ExponentialArithmeticLevelBounds
import P.PureShimura.B.BoundedAbelianFrameLiftAssembly
import P.PureShimura.C.ConductorFactorizationEstimates
import P.PureShimura.L.LiftedCellExistenceAssembly
import P.PureShimura.A.AdelicClosureOfArithmeticPoints
import P.PureShimura.C.CentralizerConjugacyAndOrbitBounds
import P.PureShimura.A.ArithmeticOrbitFixedSpaceCovers
import P.PureShimura.C.CongruenceSetCountingAssembly
import P.PureShimura.C.ComplexifiedRationalSpans
import P.PureShimura.M.ModularImageFiniteIndexAssembly
import P.PureShimura.M.ModelTransitionBoundsAssembly
import P.PureShimura.R.ReductionExistenceFinal
import P.PureShimura.G.GaloisDescentForReductionData
import P.PureShimura.C.ComponentBoundsAssemblyDraft
import P.PureShimura.R.RetractionPadicIntertwining
import P.PureShimura.P.PadicLimitsOfIntegerSequences
import P.PureShimura.F.FiltrationApproximationDescent
import P.PureShimura.A.ArchimedeanTraceBoundPieces
import P.PureShimura.P.PadicLowerWeightApproximation
import P.PureShimura.B.BoundedSubdatumReductionProof
import P.PureShimura.K.KillingResidueQuadraticForm
import P.PureShimura.H.HermitianProjectorTraceInequalities
import P.PureShimura.T.ThetaContinuationFirstProof
import P.PureShimura.P.PadicEmbeddingsAndNormBounds
import P.PureShimura.I.IdealDivisorCountsAndUnitModulus
import P.PureShimura.S.SmallNormIdealRepresentatives
import P.PureShimura.Q.QuadraticSubfieldsGaloisCount
import P.PureShimura.R.RootDecompositionAndKillingFormComparison
import P.PureShimura.K.KillingFormRepresentationBounds
import P.PureShimura.R.RootDataFixedRootsCounting
import P.PureShimura.P.ParabolicSubspaceFromLargeRootSum
import P.PureShimura.F.FiltrationStabilizerRelativeIndex
import P.PureShimura.L.LocalChartRetractionCompat
import P.PureShimura.C.ComplexSpanIntegralityAssembly
import P.PureShimura.S.SingleWeightProjectorsAndFinitenessBranch
import P.PureShimura.C.CommutingSemisimpleSetCardinality
import P.PureShimura.L.LieWeightFiltrationBlockConjugation
import P.PureShimura.W.WeightProjectorTorusConjugation
import P.PureShimura.F.FiltrationAndPadicMatrixBounds
import P.PureShimura.W.WeightOneOrbitCount
import P.PureShimura.C.CongruenceIndexCountingAssembly
import P.PureShimura.C.ConjugationIntoLevelThreeSubgroup
import P.PureShimura.T.TorusConjugationProjectorBounds

set_option autoImplicit false
namespace PureShimura2.GeometricPointStabilizers.everyAtom
open PadicLevelBounds
theorem arithmetic_point_bound_of_theta_and_lie_inputs (_ : Siegel2.F.domainAutomorphismProperties) (_ : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (_ : F.MinimalLieDomainProperties) (_ : E.ArithmeticElementsLiftToSiegel) (_ : TorusDecompositionFacts) (_ : uniformPointStabilizerBound) (_ : FixedPointDegreeSumBound) (_ : ChartPointLiftsAlongMorphism) (_ : ModularFormSpaceAxioms) (_ : BoundedDenominatorStatement) {S : Scheme2}
    (_ : SubdataAndModularForms.ModelProjectiveEmbeddingBounds S) : uniformLevelBound := by
  have := good_reduction_bound_holds2; have := unipotent_exponential_bounds; have := unipotent_word_reach; have := hasModularRealizations_holds; have := finiteness_branch_holds3; have := commuting_set_card_bound; have := congruence_cover_count
  have := torus_conj_bound; have := conjugation_bound_holds; have := structure_properties; have := main_reduction6; have := reduction_extension_holds; have := transcendental_ratio_disc_variation
  have := HasBoundedProjectiveCoords.main_statement_of_inputs4; have := HasBoundedProjectiveCoords.rational_norm_bound_holds; have := HasBoundedProjectiveCoords.divisor_bound_holds; have := HasBoundedProjectiveCoords.unit_modulus_count_bound_holds; have := HasBoundedProjectiveCoords.evalRight; have := HasBoundedProjectiveCoords.weightLevelSet; have := HasBoundedProjectiveCoords.hqMem3
  have := AdelicCongruence.arithmetic_group_properties_hold; have := AdelicCongruence.set; have := HasTaggedMatrixLimit.ultralimitFiltration; have := EquivariantBasisChanges.idempotent_bound_holds; have := Bounds22.projection_bounds
  have : boundedQuotientFamily := by apply bounded_quotient_family_of_inputs2 <;> with_reducible assumption
  have : BoundedProjectorRealization := by apply NilpotentWeightDecomposition.degree_closure_realization <;> with_reducible assumption
  have : WeightOneCaseOrbitCount := by apply NilpotentWeightDecomposition.weight_one_orbit_count_of_family <;> with_reducible assumption
  have : Sl2CaseOrbitCount := by apply index_bound <;> with_reducible assumption
  have : Sl2CaseConjugateInverse := by apply sl2_case_conj_inverse <;> with_reducible assumption
  have : PadicLevelBounds.BoundedSymplecticDiagonalization := by apply bounded_diagonalization_of_projectors <;> with_reducible assumption
  have : embeddingDomainCorrespondence := by apply IntegralBoundedRelation.hermitianDomain2 <;> with_reducible assumption
  have : largeEntryWitnessStatement := by apply IntegralBoundedRelation.main_of_structure_reduction <;> with_reducible assumption
  have : polynomialClosureProperties := by apply IntegralBoundedRelation.right_base_of_compatible_forms <;> with_reducible assumption
  have : RetractionForLocalCharts := by apply exponentialTransportMatrix.energy <;> with_reducible assumption
  have : centralIdempotentDataStatement := by apply ComplexRootDecomposition.main_assembly7 <;> with_reducible assumption
  have : boundedAbelianFrameLift := by apply AbelianFrameLift.boundedAbelianFrameLift_of_parts <;> with_reducible assumption
  have : conductorBoundStatement := by apply conductor_bound_of_inputs2 <;> with_reducible assumption
  have : LocalIntegrality2 := by apply AdelicCongruence.auxiliary_bound_of_function_estimate <;> with_reducible assumption
  have : cellCountingStatement := by apply AdelicCongruence.local_spec_transfer <;> with_reducible assumption
  have : fixedPointOrbitBound := by apply Ab.boundExists <;> with_reducible assumption
  have : cellOrbitBoundStatement := by apply AdelicCongruence.cell_orbit_bound_of_fixed_point <;> with_reducible assumption
  have : reductionExistsStatement := by apply CellAssignment.reduction_exists_of_domain_props <;> with_reducible assumption
  have : ComponentBoundsAssembly := by apply CellAssignment.component_bounds_assembly <;> with_reducible assumption
  have : heightsStatementFromUniform := by apply HeightsFromUniform.heightsStatement_of_uniform <;> with_reducible assumption
  have : liftedCellExistsStatement := by apply LiftedCellExistence.liftedCellExists_of_inputs <;> with_reducible assumption
  have : DeepCongruenceInPGroup := by apply CellAssignment.step_of_residuePowerLifting <;> with_reducible assumption
  have : ModularImageFiniteIndex := by apply ModularImageIndex.modularImageFiniteIndex_of_inputs <;> with_reducible assumption
  have : TraceProjectionValuationBound := by apply Instances3.traceProjectionBound_of_inputs <;> with_reducible assumption
  have : BlockAnnihilationCriterion := by apply Instances3.haStep <;> with_reducible assumption
  have : BoundedSubdatumReduction := by apply ShiftedBaseIndex.hbStep <;> with_reducible assumption
  have : FrobeniusProjectiveFiltration := by apply ShiftedBaseIndex.projective_filtration_of_diagonalization <;> with_reducible assumption
  have : ModelTransitionBounds := by apply ModelTransition.exists_bounded_algebraic_lift <;> with_reducible assumption
  apply LevelBoundAlgebraic.levelBound_holds2 S <;> with_reducible assumption
end PureShimura2.GeometricPointStabilizers.everyAtom
