/- Reading edition
Packages the framework, Lie, analytic, arithmetic and statement inputs as bundled
structures and chains the staged constructors to derive the Jacobi optimality statement
from unipotent class hypotheses.
-/

import P.MixedShimura.O.OptimalSubvarietyFinitenessStatements
import P.Siegel.A.AuxiliaryResultAssembly
import P.Siegel.A.AnalyticGeometryInputStatements

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

structure GeometricAndArithmeticHypotheses : Prop where
  f : Siegel2.AuxiliaryResults15
  base : Siegel2.ThetaBaseExistence
  red : Siegel2.AdaptedPolynomialBasis
  normalized_theta_galois_existence : Siegel2.NormalizedThetaGaloisExistence
  galois_symplectic_action_transport : Siegel2.GaloisSymplecticActionTransport
  galois_inverse_and_commutant : Siegel2.GaloisInverseAndCommutantTransport
  galois_composition_and_level_four : Siegel2.GaloisCompositionAndLevelFourAction
  auxBound14 : Siegel2.ConjugateExistenceAtEveryLevel
  conj : Siegel2.GaloisTransportOfLieDomains
  exists_theta_specialSet : Siegel2.ThetaSpecialSetSpecification
  c0 : Siegel2.AnalyticUniformization.ArithmeticComputability
  hUniformizationInput : Siegel2.AnalyticUniformization.InverseFunctionTheorem2
  closureProp2 : Siegel2.Count2.GermCountingHypothesis
  chart2 : Siegel2.Count2.heightBound24
  analyticOnNhd_of_differentiableOn : Siegel2.Count2.WronskianJacobianBound
structure auxiliaryForms : Prop where
  hML2 : MixedShimura2.LieBlockAlgebraStatement
  hOptimalInput : MixedShimura2.JacobiGroupLiftStatement
  hSymmetricInput : MixedShimura2.MixedCoordinateStatement
  hMFourth : MixedShimura2.ComplexStructureEquivariance
  hMatrixInput : MixedShimura2.MumfordTateAlgebraStatement
  subvar : MixedShimura2.ConjugationTransportStatement
  subvarSpec : MixedShimura2.UnipotentDecompositionStatement
  dataExists : MixedShimura2.WeaklySpecialChartStatement
  hPartitionInput : MixedShimura2.WeaklySpecialLatticeStatement
  algebraic : MixedShimura2.AnalyticCoveringStatement
  orbitEquiv : MixedShimura2.ProductCompatibilityStatement
  faithfulEmb : MixedShimura2.FaithfulEmbeddingsFromColumns
  hMonoLeft2 : MixedShimura2.IntegerSolutionBoundStatement
  optimalHeight : MixedShimura2.weightSpan
  closureProp : MixedShimura2.SquareMatrix3
  optimalSL : MixedShimura2.ExistsPointCommutingWithLieCentralizer
  minimalSubvarieties : MixedShimura2.SL
  indepBound : MixedShimura2.OrbitDimensionAndIntersectionFormula
  rankBound : MixedShimura2.rankInvariant
  projector : MixedShimura2.TangentSpaceEquationsStatement
  projRealize : MixedShimura2.BoundedLieGeneratorsStatement
  projectorRealization : MixedShimura2.BoundedProjectorRealization
structure Inputs2 : Prop where
  genericPoint3 : MixedShimura2.LocalSetupExists
  chartLift : MixedShimura2.AnalyticCoverDimensionBound
  hRK : MixedShimura2.hLambdaR
  optimalAlg : MixedShimura2.TaggedLimitProperty
  growth2 : MixedShimura2.DerivationFromBoundedRelations
  polyApprox : MixedShimura2.RankLocusEquationsStatement
  transport3 : MixedShimura2.GaloisBoundedFinitenessStatement
  projTransport : MixedShimura2.ProjectedTransportBound
structure factorization3 : Prop where
  hScaledBasis : MixedShimura2.RelativeScaledBasisBound
  hB1 : MixedShimura2.hBOne
  dupHeightLower : MixedShimura2.DuplicationModelHeightLowerBound
  frobBase : MixedShimura2.unipotentGrowth
  scaledBound2 : MixedShimura2.ThetaTransformationLaw
  hMLeB2 : MixedShimura2.isBoundedMeasurable2
  valuationEst : MixedShimura2.GaloisTransportExistence
  weightBound2 : MixedShimura2.GaloisTransportGroupoid
  gaussBound : MixedShimura2.GaloisTransportUnique
  reductionBound : MixedShimura2.TransportPreservesDimension
  hThetaSum : MixedShimura2.GaloisTransportExists
  optimalFinite : MixedShimura2.IsTaylorDominated
  hBoundInput4 : MixedShimura2.BoundedDiagonalTorsion
  hDepth8 : MixedShimura2.uniformThetaSelfBound
  hDefMatrix : MixedShimura2.DefiningMatrixHeightBound
  stabilizer2 : MixedShimura2.ThetaModelExistence
  degBound3 : MixedShimura2.AnalyticCurveStatement
  hBoundInput3 : MixedShimura2.MonomialCoordinateCompatibility
  frobStep : MixedShimura2.ThetaModelSpecStatement
  modelPairs : MixedShimura2.BoundedModelPairsExist
  uniformConst : MixedShimura2.IntegerPointCurveStatement
structure hasModularRealizations : Prop where
  hAssembled : MixedShimura2.ClosedZeroLocusOfGrowthBound
  hPowResult : MixedShimura2.DiscTranscendenceStatement
  hMatrixResult : MixedShimura2.ExceptionalLocusStatement
  hMainResult : MixedShimura2.AnalyticChartCoverStatement
structure OptimalSubvarietyHypotheses : Prop where
  thetaPre : MixedShimura2.UltralimitSpecializationStatement
  thetaCompare : MixedShimura2.AnalyticFamilyThroughPointsStatement
  optimalBounded : MixedShimura2.boundedThetaComparisonData
  entropyBound : MixedShimura2.CurveAtypicalityStatement
  optimalDegree : MixedShimura2.GrowthStatement
  adaptedPre : MixedShimura2.CurveInvarianceStatement
  hWeightEstimates : MixedShimura2.PointCountingStatement
  adaptedEst : MixedShimura2.AdaptedValuationEstimates
  hLengthStep : MixedShimura2.InducedHomFamilyExists
  uniformity2 : MixedShimura2.boundedSectionSpan
  finiteness3 : MixedShimura2.optFiniteOfCoreAndLift
  orbitBound : MixedShimura2.FullFinitenessImpliesMixedStatement
  orbitCount : MixedShimura2.UnipotentFinitenessImpliesJacobiStatement
structure SuccessiveGeometricImplications : Prop where
  initStage : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement
  liftStage : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement
  reduceStage : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement
  chartStage : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance
  mumfordTate_of_inputs : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance → MixedShimura2.MumfordTateAlgebraStatement
  subvarStage : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance → MixedShimura2.MumfordTateAlgebraStatement → MixedShimura2.ConjugationTransportStatement
  specStage : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance → MixedShimura2.MumfordTateAlgebraStatement → MixedShimura2.ConjugationTransportStatement → MixedShimura2.UnipotentDecompositionStatement
  dataStage : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance → MixedShimura2.MumfordTateAlgebraStatement → MixedShimura2.ConjugationTransportStatement → MixedShimura2.UnipotentDecompositionStatement → MixedShimura2.WeaklySpecialChartStatement
  partitionStage : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance → MixedShimura2.MumfordTateAlgebraStatement → MixedShimura2.ConjugationTransportStatement → MixedShimura2.UnipotentDecompositionStatement → MixedShimura2.WeaklySpecialChartStatement → MixedShimura2.WeaklySpecialLatticeStatement
  algebraicStage : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance → MixedShimura2.MumfordTateAlgebraStatement → MixedShimura2.ConjugationTransportStatement → MixedShimura2.UnipotentDecompositionStatement → MixedShimura2.WeaklySpecialChartStatement → MixedShimura2.WeaklySpecialLatticeStatement → MixedShimura2.AnalyticCoveringStatement
  orbitStage : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance → MixedShimura2.MumfordTateAlgebraStatement → MixedShimura2.ConjugationTransportStatement → MixedShimura2.UnipotentDecompositionStatement → MixedShimura2.WeaklySpecialChartStatement → MixedShimura2.WeaklySpecialLatticeStatement → MixedShimura2.AnalyticCoveringStatement → MixedShimura2.ProductCompatibilityStatement
  embedStage2 : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance → MixedShimura2.MumfordTateAlgebraStatement → MixedShimura2.ConjugationTransportStatement → MixedShimura2.UnipotentDecompositionStatement → MixedShimura2.WeaklySpecialChartStatement → MixedShimura2.WeaklySpecialLatticeStatement → MixedShimura2.AnalyticCoveringStatement → MixedShimura2.ProductCompatibilityStatement → MixedShimura2.FaithfulEmbeddingsFromColumns
  latticeStage : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance → MixedShimura2.MumfordTateAlgebraStatement → MixedShimura2.ConjugationTransportStatement → MixedShimura2.UnipotentDecompositionStatement → MixedShimura2.WeaklySpecialChartStatement → MixedShimura2.WeaklySpecialLatticeStatement → MixedShimura2.AnalyticCoveringStatement → MixedShimura2.ProductCompatibilityStatement → MixedShimura2.FaithfulEmbeddingsFromColumns → MixedShimura2.IntegerSolutionBoundStatement
  rankStage : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance → MixedShimura2.MumfordTateAlgebraStatement → MixedShimura2.ConjugationTransportStatement → MixedShimura2.UnipotentDecompositionStatement → MixedShimura2.WeaklySpecialChartStatement → MixedShimura2.WeaklySpecialLatticeStatement → MixedShimura2.AnalyticCoveringStatement → MixedShimura2.ProductCompatibilityStatement → MixedShimura2.FaithfulEmbeddingsFromColumns → MixedShimura2.IntegerSolutionBoundStatement → MixedShimura2.weightSpan
  projectorStage : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance → MixedShimura2.MumfordTateAlgebraStatement → MixedShimura2.ConjugationTransportStatement → MixedShimura2.UnipotentDecompositionStatement → MixedShimura2.WeaklySpecialChartStatement → MixedShimura2.WeaklySpecialLatticeStatement → MixedShimura2.AnalyticCoveringStatement → MixedShimura2.ProductCompatibilityStatement → MixedShimura2.FaithfulEmbeddingsFromColumns → MixedShimura2.IntegerSolutionBoundStatement → MixedShimura2.weightSpan → MixedShimura2.SquareMatrix3
  comparisonConsequences : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance → MixedShimura2.MumfordTateAlgebraStatement → MixedShimura2.ConjugationTransportStatement → MixedShimura2.UnipotentDecompositionStatement → MixedShimura2.WeaklySpecialChartStatement → MixedShimura2.WeaklySpecialLatticeStatement → MixedShimura2.AnalyticCoveringStatement → MixedShimura2.ProductCompatibilityStatement → MixedShimura2.FaithfulEmbeddingsFromColumns → MixedShimura2.IntegerSolutionBoundStatement → MixedShimura2.weightSpan → MixedShimura2.SquareMatrix3 → MixedShimura2.ExistsPointCommutingWithLieCentralizer
  realizeStage : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance → MixedShimura2.MumfordTateAlgebraStatement → MixedShimura2.ConjugationTransportStatement → MixedShimura2.UnipotentDecompositionStatement → MixedShimura2.WeaklySpecialChartStatement → MixedShimura2.WeaklySpecialLatticeStatement → MixedShimura2.AnalyticCoveringStatement → MixedShimura2.ProductCompatibilityStatement → MixedShimura2.FaithfulEmbeddingsFromColumns → MixedShimura2.IntegerSolutionBoundStatement → MixedShimura2.weightSpan → MixedShimura2.SquareMatrix3 → MixedShimura2.ExistsPointCommutingWithLieCentralizer → MixedShimura2.SL
  independent_lattice_bound_of_inputs : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance → MixedShimura2.MumfordTateAlgebraStatement → MixedShimura2.ConjugationTransportStatement → MixedShimura2.UnipotentDecompositionStatement → MixedShimura2.WeaklySpecialChartStatement → MixedShimura2.WeaklySpecialLatticeStatement → MixedShimura2.AnalyticCoveringStatement → MixedShimura2.ProductCompatibilityStatement → MixedShimura2.FaithfulEmbeddingsFromColumns → MixedShimura2.IntegerSolutionBoundStatement → MixedShimura2.weightSpan → MixedShimura2.SquareMatrix3 → MixedShimura2.ExistsPointCommutingWithLieCentralizer → MixedShimura2.SL → MixedShimura2.OrbitDimensionAndIntersectionFormula
  genericStage : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance → MixedShimura2.MumfordTateAlgebraStatement → MixedShimura2.ConjugationTransportStatement → MixedShimura2.UnipotentDecompositionStatement → MixedShimura2.WeaklySpecialChartStatement → MixedShimura2.WeaklySpecialLatticeStatement → MixedShimura2.AnalyticCoveringStatement → MixedShimura2.ProductCompatibilityStatement → MixedShimura2.FaithfulEmbeddingsFromColumns → MixedShimura2.IntegerSolutionBoundStatement → MixedShimura2.weightSpan → MixedShimura2.SquareMatrix3 → MixedShimura2.ExistsPointCommutingWithLieCentralizer → MixedShimura2.SL → MixedShimura2.OrbitDimensionAndIntersectionFormula → MixedShimura2.rankInvariant
  growthStage : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance → MixedShimura2.MumfordTateAlgebraStatement → MixedShimura2.ConjugationTransportStatement → MixedShimura2.UnipotentDecompositionStatement → MixedShimura2.WeaklySpecialChartStatement → MixedShimura2.WeaklySpecialLatticeStatement → MixedShimura2.AnalyticCoveringStatement → MixedShimura2.ProductCompatibilityStatement → MixedShimura2.FaithfulEmbeddingsFromColumns → MixedShimura2.IntegerSolutionBoundStatement → MixedShimura2.weightSpan → MixedShimura2.SquareMatrix3 → MixedShimura2.ExistsPointCommutingWithLieCentralizer → MixedShimura2.SL → MixedShimura2.OrbitDimensionAndIntersectionFormula → MixedShimura2.rankInvariant → MixedShimura2.TangentSpaceEquationsStatement
  approxStage : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance → MixedShimura2.MumfordTateAlgebraStatement → MixedShimura2.ConjugationTransportStatement → MixedShimura2.UnipotentDecompositionStatement → MixedShimura2.WeaklySpecialChartStatement → MixedShimura2.WeaklySpecialLatticeStatement → MixedShimura2.AnalyticCoveringStatement → MixedShimura2.ProductCompatibilityStatement → MixedShimura2.FaithfulEmbeddingsFromColumns → MixedShimura2.IntegerSolutionBoundStatement → MixedShimura2.weightSpan → MixedShimura2.SquareMatrix3 → MixedShimura2.ExistsPointCommutingWithLieCentralizer → MixedShimura2.SL → MixedShimura2.OrbitDimensionAndIntersectionFormula → MixedShimura2.rankInvariant → MixedShimura2.TangentSpaceEquationsStatement → MixedShimura2.BoundedLieGeneratorsStatement
  transportStage : GeometricAndArithmeticHypotheses → MixedShimura2.LieBlockAlgebraStatement → MixedShimura2.JacobiGroupLiftStatement → MixedShimura2.MixedCoordinateStatement → MixedShimura2.ComplexStructureEquivariance → MixedShimura2.MumfordTateAlgebraStatement → MixedShimura2.ConjugationTransportStatement → MixedShimura2.UnipotentDecompositionStatement → MixedShimura2.WeaklySpecialChartStatement → MixedShimura2.WeaklySpecialLatticeStatement → MixedShimura2.AnalyticCoveringStatement → MixedShimura2.ProductCompatibilityStatement → MixedShimura2.FaithfulEmbeddingsFromColumns → MixedShimura2.IntegerSolutionBoundStatement → MixedShimura2.weightSpan → MixedShimura2.SquareMatrix3 → MixedShimura2.ExistsPointCommutingWithLieCentralizer → MixedShimura2.SL → MixedShimura2.OrbitDimensionAndIntersectionFormula → MixedShimura2.rankInvariant → MixedShimura2.TangentSpaceEquationsStatement → MixedShimura2.BoundedLieGeneratorsStatement → MixedShimura2.BoundedProjectorRealization
  genericOf : GeometricAndArithmeticHypotheses → MixedShimura2.LocalSetupExists
  chartOf : GeometricAndArithmeticHypotheses → MixedShimura2.LocalSetupExists → MixedShimura2.AnalyticCoverDimensionBound
  rankOf : GeometricAndArithmeticHypotheses → MixedShimura2.LocalSetupExists → MixedShimura2.AnalyticCoverDimensionBound → MixedShimura2.hLambdaR
  weightOf : GeometricAndArithmeticHypotheses → MixedShimura2.LocalSetupExists → MixedShimura2.AnalyticCoverDimensionBound → MixedShimura2.hLambdaR → MixedShimura2.TaggedLimitProperty
  growthOf : GeometricAndArithmeticHypotheses → MixedShimura2.LocalSetupExists → MixedShimura2.AnalyticCoverDimensionBound → MixedShimura2.hLambdaR → MixedShimura2.TaggedLimitProperty → MixedShimura2.DerivationFromBoundedRelations
  approxOf : GeometricAndArithmeticHypotheses → MixedShimura2.LocalSetupExists → MixedShimura2.AnalyticCoverDimensionBound → MixedShimura2.hLambdaR → MixedShimura2.TaggedLimitProperty → MixedShimura2.DerivationFromBoundedRelations → MixedShimura2.RankLocusEquationsStatement
  transportOf : GeometricAndArithmeticHypotheses → MixedShimura2.LocalSetupExists → MixedShimura2.AnalyticCoverDimensionBound → MixedShimura2.hLambdaR → MixedShimura2.TaggedLimitProperty → MixedShimura2.DerivationFromBoundedRelations → MixedShimura2.RankLocusEquationsStatement → MixedShimura2.GaloisBoundedFinitenessStatement
  projTransportOf : GeometricAndArithmeticHypotheses → MixedShimura2.LocalSetupExists → MixedShimura2.AnalyticCoverDimensionBound → MixedShimura2.hLambdaR → MixedShimura2.TaggedLimitProperty → MixedShimura2.DerivationFromBoundedRelations → MixedShimura2.RankLocusEquationsStatement → MixedShimura2.GaloisBoundedFinitenessStatement → MixedShimura2.ProjectedTransportBound
  scaledBasisOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound
  minorsOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne
  dupHeightOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne → MixedShimura2.DuplicationModelHeightLowerBound
  frobOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne → MixedShimura2.DuplicationModelHeightLowerBound → MixedShimura2.unipotentGrowth
  theta_transformation_law_holds : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne → MixedShimura2.DuplicationModelHeightLowerBound → MixedShimura2.unipotentGrowth → MixedShimura2.ThetaTransformationLaw
  detProdOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne → MixedShimura2.DuplicationModelHeightLowerBound → MixedShimura2.unipotentGrowth → MixedShimura2.ThetaTransformationLaw → MixedShimura2.isBoundedMeasurable2
  transport_existence_holds : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne → MixedShimura2.DuplicationModelHeightLowerBound → MixedShimura2.unipotentGrowth → MixedShimura2.ThetaTransformationLaw → MixedShimura2.isBoundedMeasurable2 → MixedShimura2.GaloisTransportExistence
  transport_groupoid_holds : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne → MixedShimura2.DuplicationModelHeightLowerBound → MixedShimura2.unipotentGrowth → MixedShimura2.ThetaTransformationLaw → MixedShimura2.isBoundedMeasurable2 → MixedShimura2.GaloisTransportExistence → MixedShimura2.GaloisTransportGroupoid
  transport_unique_holds : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne → MixedShimura2.DuplicationModelHeightLowerBound → MixedShimura2.unipotentGrowth → MixedShimura2.ThetaTransformationLaw → MixedShimura2.isBoundedMeasurable2 → MixedShimura2.GaloisTransportExistence → MixedShimura2.GaloisTransportGroupoid → MixedShimura2.GaloisTransportUnique
  transport_preserves_dim_holds : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne → MixedShimura2.DuplicationModelHeightLowerBound → MixedShimura2.unipotentGrowth → MixedShimura2.ThetaTransformationLaw → MixedShimura2.isBoundedMeasurable2 → MixedShimura2.GaloisTransportExistence → MixedShimura2.GaloisTransportGroupoid → MixedShimura2.GaloisTransportUnique → MixedShimura2.TransportPreservesDimension
  galois_transport_exists_holds : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne → MixedShimura2.DuplicationModelHeightLowerBound → MixedShimura2.unipotentGrowth → MixedShimura2.ThetaTransformationLaw → MixedShimura2.isBoundedMeasurable2 → MixedShimura2.GaloisTransportExistence → MixedShimura2.GaloisTransportGroupoid → MixedShimura2.GaloisTransportUnique → MixedShimura2.TransportPreservesDimension → MixedShimura2.GaloisTransportExists
  valuationOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne → MixedShimura2.DuplicationModelHeightLowerBound → MixedShimura2.unipotentGrowth → MixedShimura2.ThetaTransformationLaw → MixedShimura2.isBoundedMeasurable2 → MixedShimura2.GaloisTransportExistence → MixedShimura2.GaloisTransportGroupoid → MixedShimura2.GaloisTransportUnique → MixedShimura2.TransportPreservesDimension → MixedShimura2.GaloisTransportExists → MixedShimura2.IsTaylorDominated
  weightBoundOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne → MixedShimura2.DuplicationModelHeightLowerBound → MixedShimura2.unipotentGrowth → MixedShimura2.ThetaTransformationLaw → MixedShimura2.isBoundedMeasurable2 → MixedShimura2.GaloisTransportExistence → MixedShimura2.GaloisTransportGroupoid → MixedShimura2.GaloisTransportUnique → MixedShimura2.TransportPreservesDimension → MixedShimura2.GaloisTransportExists → MixedShimura2.IsTaylorDominated → MixedShimura2.BoundedDiagonalTorsion
  gaussOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne → MixedShimura2.DuplicationModelHeightLowerBound → MixedShimura2.unipotentGrowth → MixedShimura2.ThetaTransformationLaw → MixedShimura2.isBoundedMeasurable2 → MixedShimura2.GaloisTransportExistence → MixedShimura2.GaloisTransportGroupoid → MixedShimura2.GaloisTransportUnique → MixedShimura2.TransportPreservesDimension → MixedShimura2.GaloisTransportExists → MixedShimura2.IsTaylorDominated → MixedShimura2.BoundedDiagonalTorsion → MixedShimura2.uniformThetaSelfBound
  matrixHeightBounds : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne → MixedShimura2.DuplicationModelHeightLowerBound → MixedShimura2.unipotentGrowth → MixedShimura2.ThetaTransformationLaw → MixedShimura2.isBoundedMeasurable2 → MixedShimura2.GaloisTransportExistence → MixedShimura2.GaloisTransportGroupoid → MixedShimura2.GaloisTransportUnique → MixedShimura2.TransportPreservesDimension → MixedShimura2.GaloisTransportExists → MixedShimura2.IsTaylorDominated → MixedShimura2.BoundedDiagonalTorsion → MixedShimura2.uniformThetaSelfBound → MixedShimura2.DefiningMatrixHeightBound
  reductionOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne → MixedShimura2.DuplicationModelHeightLowerBound → MixedShimura2.unipotentGrowth → MixedShimura2.ThetaTransformationLaw → MixedShimura2.isBoundedMeasurable2 → MixedShimura2.GaloisTransportExistence → MixedShimura2.GaloisTransportGroupoid → MixedShimura2.GaloisTransportUnique → MixedShimura2.TransportPreservesDimension → MixedShimura2.GaloisTransportExists → MixedShimura2.IsTaylorDominated → MixedShimura2.BoundedDiagonalTorsion → MixedShimura2.uniformThetaSelfBound → MixedShimura2.DefiningMatrixHeightBound → MixedShimura2.ThetaModelExistence
  diagOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne → MixedShimura2.DuplicationModelHeightLowerBound → MixedShimura2.unipotentGrowth → MixedShimura2.ThetaTransformationLaw → MixedShimura2.isBoundedMeasurable2 → MixedShimura2.GaloisTransportExistence → MixedShimura2.GaloisTransportGroupoid → MixedShimura2.GaloisTransportUnique → MixedShimura2.TransportPreservesDimension → MixedShimura2.GaloisTransportExists → MixedShimura2.IsTaylorDominated → MixedShimura2.BoundedDiagonalTorsion → MixedShimura2.uniformThetaSelfBound → MixedShimura2.DefiningMatrixHeightBound → MixedShimura2.ThetaModelExistence → MixedShimura2.AnalyticCurveStatement
  stabilizerOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne → MixedShimura2.DuplicationModelHeightLowerBound → MixedShimura2.unipotentGrowth → MixedShimura2.ThetaTransformationLaw → MixedShimura2.isBoundedMeasurable2 → MixedShimura2.GaloisTransportExistence → MixedShimura2.GaloisTransportGroupoid → MixedShimura2.GaloisTransportUnique → MixedShimura2.TransportPreservesDimension → MixedShimura2.GaloisTransportExists → MixedShimura2.IsTaylorDominated → MixedShimura2.BoundedDiagonalTorsion → MixedShimura2.uniformThetaSelfBound → MixedShimura2.DefiningMatrixHeightBound → MixedShimura2.ThetaModelExistence → MixedShimura2.AnalyticCurveStatement → MixedShimura2.MonomialCoordinateCompatibility
  degreeOf2 : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne → MixedShimura2.DuplicationModelHeightLowerBound → MixedShimura2.unipotentGrowth → MixedShimura2.ThetaTransformationLaw → MixedShimura2.isBoundedMeasurable2 → MixedShimura2.GaloisTransportExistence → MixedShimura2.GaloisTransportGroupoid → MixedShimura2.GaloisTransportUnique → MixedShimura2.TransportPreservesDimension → MixedShimura2.GaloisTransportExists → MixedShimura2.IsTaylorDominated → MixedShimura2.BoundedDiagonalTorsion → MixedShimura2.uniformThetaSelfBound → MixedShimura2.DefiningMatrixHeightBound → MixedShimura2.ThetaModelExistence → MixedShimura2.AnalyticCurveStatement → MixedShimura2.MonomialCoordinateCompatibility → MixedShimura2.ThetaModelSpecStatement
  modelPairsOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne → MixedShimura2.DuplicationModelHeightLowerBound → MixedShimura2.unipotentGrowth → MixedShimura2.ThetaTransformationLaw → MixedShimura2.isBoundedMeasurable2 → MixedShimura2.GaloisTransportExistence → MixedShimura2.GaloisTransportGroupoid → MixedShimura2.GaloisTransportUnique → MixedShimura2.TransportPreservesDimension → MixedShimura2.GaloisTransportExists → MixedShimura2.IsTaylorDominated → MixedShimura2.BoundedDiagonalTorsion → MixedShimura2.uniformThetaSelfBound → MixedShimura2.DefiningMatrixHeightBound → MixedShimura2.ThetaModelExistence → MixedShimura2.AnalyticCurveStatement → MixedShimura2.MonomialCoordinateCompatibility → MixedShimura2.ThetaModelSpecStatement → MixedShimura2.BoundedModelPairsExist
  uniformConstOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → MixedShimura2.RelativeScaledBasisBound → MixedShimura2.hBOne → MixedShimura2.DuplicationModelHeightLowerBound → MixedShimura2.unipotentGrowth → MixedShimura2.ThetaTransformationLaw → MixedShimura2.isBoundedMeasurable2 → MixedShimura2.GaloisTransportExistence → MixedShimura2.GaloisTransportGroupoid → MixedShimura2.GaloisTransportUnique → MixedShimura2.TransportPreservesDimension → MixedShimura2.GaloisTransportExists → MixedShimura2.IsTaylorDominated → MixedShimura2.BoundedDiagonalTorsion → MixedShimura2.uniformThetaSelfBound → MixedShimura2.DefiningMatrixHeightBound → MixedShimura2.ThetaModelExistence → MixedShimura2.AnalyticCurveStatement → MixedShimura2.MonomialCoordinateCompatibility → MixedShimura2.ThetaModelSpecStatement → MixedShimura2.BoundedModelPairsExist → MixedShimura2.IntegerPointCurveStatement
  multiplicity_degree_bound_of_inputs : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → MixedShimura2.ClosedZeroLocusOfGrowthBound
  disc_transcendence_of_inputs : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → MixedShimura2.ClosedZeroLocusOfGrowthBound → MixedShimura2.DiscTranscendenceStatement
  exceptional_locus_of_inputs : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → MixedShimura2.ClosedZeroLocusOfGrowthBound → MixedShimura2.DiscTranscendenceStatement → MixedShimura2.ExceptionalLocusStatement
  final_statement_of_inputs2 : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → MixedShimura2.ClosedZeroLocusOfGrowthBound → MixedShimura2.DiscTranscendenceStatement → MixedShimura2.ExceptionalLocusStatement → MixedShimura2.AnalyticChartCoverStatement
  thetaPreOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → hasModularRealizations → MixedShimura2.UltralimitSpecializationStatement
  analytic_family_statement_of_inputs : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → hasModularRealizations → MixedShimura2.UltralimitSpecializationStatement → MixedShimura2.AnalyticFamilyThroughPointsStatement
  bounded_theta_comparison_of_inputs : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → hasModularRealizations → MixedShimura2.UltralimitSpecializationStatement → MixedShimura2.AnalyticFamilyThroughPointsStatement → MixedShimura2.boundedThetaComparisonData
  entropyOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → hasModularRealizations → MixedShimura2.UltralimitSpecializationStatement → MixedShimura2.AnalyticFamilyThroughPointsStatement → MixedShimura2.boundedThetaComparisonData → MixedShimura2.CurveAtypicalityStatement
  finiteEntropyOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → hasModularRealizations → MixedShimura2.UltralimitSpecializationStatement → MixedShimura2.AnalyticFamilyThroughPointsStatement → MixedShimura2.boundedThetaComparisonData → MixedShimura2.CurveAtypicalityStatement → MixedShimura2.GrowthStatement
  adaptedPreOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → hasModularRealizations → MixedShimura2.UltralimitSpecializationStatement → MixedShimura2.AnalyticFamilyThroughPointsStatement → MixedShimura2.boundedThetaComparisonData → MixedShimura2.CurveAtypicalityStatement → MixedShimura2.GrowthStatement → MixedShimura2.CurveInvarianceStatement
  adaptedMidOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → hasModularRealizations → MixedShimura2.UltralimitSpecializationStatement → MixedShimura2.AnalyticFamilyThroughPointsStatement → MixedShimura2.boundedThetaComparisonData → MixedShimura2.CurveAtypicalityStatement → MixedShimura2.GrowthStatement → MixedShimura2.CurveInvarianceStatement → MixedShimura2.PointCountingStatement
  adaptedEstOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → hasModularRealizations → MixedShimura2.UltralimitSpecializationStatement → MixedShimura2.AnalyticFamilyThroughPointsStatement → MixedShimura2.boundedThetaComparisonData → MixedShimura2.CurveAtypicalityStatement → MixedShimura2.GrowthStatement → MixedShimura2.CurveInvarianceStatement → MixedShimura2.PointCountingStatement → MixedShimura2.AdaptedValuationEstimates
  uniformityOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → hasModularRealizations → MixedShimura2.UltralimitSpecializationStatement → MixedShimura2.AnalyticFamilyThroughPointsStatement → MixedShimura2.boundedThetaComparisonData → MixedShimura2.CurveAtypicalityStatement → MixedShimura2.GrowthStatement → MixedShimura2.CurveInvarianceStatement → MixedShimura2.PointCountingStatement → MixedShimura2.AdaptedValuationEstimates → MixedShimura2.InducedHomFamilyExists
  finitenessOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → hasModularRealizations → MixedShimura2.UltralimitSpecializationStatement → MixedShimura2.AnalyticFamilyThroughPointsStatement → MixedShimura2.boundedThetaComparisonData → MixedShimura2.CurveAtypicalityStatement → MixedShimura2.GrowthStatement → MixedShimura2.CurveInvarianceStatement → MixedShimura2.PointCountingStatement → MixedShimura2.AdaptedValuationEstimates → MixedShimura2.InducedHomFamilyExists → MixedShimura2.boundedSectionSpan
  orbitBoundOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → hasModularRealizations → MixedShimura2.UltralimitSpecializationStatement → MixedShimura2.AnalyticFamilyThroughPointsStatement → MixedShimura2.boundedThetaComparisonData → MixedShimura2.CurveAtypicalityStatement → MixedShimura2.GrowthStatement → MixedShimura2.CurveInvarianceStatement → MixedShimura2.PointCountingStatement → MixedShimura2.AdaptedValuationEstimates → MixedShimura2.InducedHomFamilyExists → MixedShimura2.boundedSectionSpan → MixedShimura2.optFiniteOfCoreAndLift
  orbitCountOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → hasModularRealizations → MixedShimura2.UltralimitSpecializationStatement → MixedShimura2.AnalyticFamilyThroughPointsStatement → MixedShimura2.boundedThetaComparisonData → MixedShimura2.CurveAtypicalityStatement → MixedShimura2.GrowthStatement → MixedShimura2.CurveInvarianceStatement → MixedShimura2.PointCountingStatement → MixedShimura2.AdaptedValuationEstimates → MixedShimura2.InducedHomFamilyExists → MixedShimura2.boundedSectionSpan → MixedShimura2.optFiniteOfCoreAndLift → MixedShimura2.FullFinitenessImpliesMixedStatement
  finalOf : GeometricAndArithmeticHypotheses → auxiliaryForms → Inputs2 → factorization3 → hasModularRealizations → MixedShimura2.UltralimitSpecializationStatement → MixedShimura2.AnalyticFamilyThroughPointsStatement → MixedShimura2.boundedThetaComparisonData → MixedShimura2.CurveAtypicalityStatement → MixedShimura2.GrowthStatement → MixedShimura2.CurveInvarianceStatement → MixedShimura2.PointCountingStatement → MixedShimura2.AdaptedValuationEstimates → MixedShimura2.InducedHomFamilyExists → MixedShimura2.boundedSectionSpan → MixedShimura2.optFiniteOfCoreAndLift → MixedShimura2.FullFinitenessImpliesMixedStatement → MixedShimura2.UnipotentFinitenessImpliesJacobiStatement
theorem SuccessiveGeometricImplications.flipFirstBlock (o : SuccessiveGeometricImplications) (G : GeometricAndArithmeticHypotheses) : auxiliaryForms :=
  have h0 := o.initStage G
  have h1 := o.liftStage G h0
  have h2 := o.reduceStage G h0 h1
  have h3 := o.chartStage G h0 h1 h2
  have h4 := o.mumfordTate_of_inputs G h0 h1 h2 h3
  have h5 := o.subvarStage G h0 h1 h2 h3 h4
  have h6 := o.specStage G h0 h1 h2 h3 h4 h5
  have h7 := o.dataStage G h0 h1 h2 h3 h4 h5 h6
  have hDepthBound5 := o.partitionStage G h0 h1 h2 h3 h4 h5 h6 h7
  have hDegBound19 := o.algebraicStage G h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5
  have hGrowthStage := o.orbitStage G h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19
  have hEmbedStage := o.embedStage2 G h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage
  have h12 := o.latticeStage G h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage
  have h13 := o.rankStage G h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage h12
  have hIndexBound24 := o.projectorStage G h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage h12 h13
  have hRankBound12 := o.comparisonConsequences G h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage h12 h13 hIndexBound24
  have hVolumeStage := o.realizeStage G h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage h12 h13 hIndexBound24 hRankBound12
  have hHeightStage := o.independent_lattice_bound_of_inputs G h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage h12 h13 hIndexBound24 hRankBound12 hVolumeStage
  have hFiberStage := o.genericStage G h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage h12 h13 hIndexBound24 hRankBound12 hVolumeStage hHeightStage
  have hDegreeBound26 := o.growthStage G h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage h12 h13 hIndexBound24 hRankBound12 hVolumeStage hHeightStage hFiberStage
  have hFinalStage := o.approxStage G h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage h12 h13 hIndexBound24 hRankBound12 hVolumeStage hHeightStage hFiberStage hDegreeBound26
  have h21 := o.transportStage G h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage h12 h13 hIndexBound24 hRankBound12 hVolumeStage hHeightStage hFiberStage hDegreeBound26 hFinalStage
  ⟨h0, h1, h2, h3, h4, h5, h6, h7, hDepthBound5, hDegBound19, hGrowthStage, hEmbedStage, h12, h13, hIndexBound24, hRankBound12, hVolumeStage, hHeightStage, hFiberStage, hDegreeBound26, hFinalStage, h21⟩
theorem SuccessiveGeometricImplications.reducedPoly (o : SuccessiveGeometricImplications) (G : GeometricAndArithmeticHypotheses) : Inputs2 :=
  have h0 := o.genericOf G
  have h1 := o.chartOf G h0
  have h2 := o.rankOf G h0 h1
  have h3 := o.weightOf G h0 h1 h2
  have h4 := o.growthOf G h0 h1 h2 h3
  have h5 := o.approxOf G h0 h1 h2 h3 h4
  have h6 := o.transportOf G h0 h1 h2 h3 h4 h5
  have h7 := o.projTransportOf G h0 h1 h2 h3 h4 h5 h6
  ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
theorem SuccessiveGeometricImplications.parameterFiber (o : SuccessiveGeometricImplications) (G : GeometricAndArithmeticHypotheses) : factorization3 :=
  have h0 := o.scaledBasisOf G (o.flipFirstBlock G) (o.reducedPoly G)
  have h1 := o.minorsOf G (o.flipFirstBlock G) (o.reducedPoly G) h0
  have h2 := o.dupHeightOf G (o.flipFirstBlock G) (o.reducedPoly G) h0 h1
  have h3 := o.frobOf G (o.flipFirstBlock G) (o.reducedPoly G) h0 h1 h2
  have h4 := o.theta_transformation_law_holds G (o.flipFirstBlock G) (o.reducedPoly G) h0 h1 h2 h3
  have h5 := o.detProdOf G (o.flipFirstBlock G) (o.reducedPoly G) h0 h1 h2 h3 h4
  have h6 := o.transport_existence_holds G (o.flipFirstBlock G) (o.reducedPoly G) h0 h1 h2 h3 h4 h5
  have h7 := o.transport_groupoid_holds G (o.flipFirstBlock G) (o.reducedPoly G) h0 h1 h2 h3 h4 h5 h6
  have hDepthBound5 := o.transport_unique_holds G (o.flipFirstBlock G) (o.reducedPoly G) h0 h1 h2 h3 h4 h5 h6 h7
  have hDegBound19 := o.transport_preserves_dim_holds G (o.flipFirstBlock G) (o.reducedPoly G) h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5
  have hGrowthStage := o.galois_transport_exists_holds G (o.flipFirstBlock G) (o.reducedPoly G) h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19
  have hEmbedStage := o.valuationOf G (o.flipFirstBlock G) (o.reducedPoly G) h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage
  have h12 := o.weightBoundOf G (o.flipFirstBlock G) (o.reducedPoly G) h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage
  have h13 := o.gaussOf G (o.flipFirstBlock G) (o.reducedPoly G) h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage h12
  have hIndexBound24 := o.matrixHeightBounds G (o.flipFirstBlock G) (o.reducedPoly G) h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage h12 h13
  have hRankBound12 := o.reductionOf G (o.flipFirstBlock G) (o.reducedPoly G) h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage h12 h13 hIndexBound24
  have hVolumeStage := o.diagOf G (o.flipFirstBlock G) (o.reducedPoly G) h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage h12 h13 hIndexBound24 hRankBound12
  have hHeightStage := o.stabilizerOf G (o.flipFirstBlock G) (o.reducedPoly G) h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage h12 h13 hIndexBound24 hRankBound12 hVolumeStage
  have hFiberStage := o.degreeOf2 G (o.flipFirstBlock G) (o.reducedPoly G) h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage h12 h13 hIndexBound24 hRankBound12 hVolumeStage hHeightStage
  have hDegreeBound26 := o.modelPairsOf G (o.flipFirstBlock G) (o.reducedPoly G) h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage h12 h13 hIndexBound24 hRankBound12 hVolumeStage hHeightStage hFiberStage
  have hFinalStage := o.uniformConstOf G (o.flipFirstBlock G) (o.reducedPoly G) h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage h12 h13 hIndexBound24 hRankBound12 hVolumeStage hHeightStage hFiberStage hDegreeBound26
  ⟨h0, h1, h2, h3, h4, h5, h6, h7, hDepthBound5, hDegBound19, hGrowthStage, hEmbedStage, h12, h13, hIndexBound24, hRankBound12, hVolumeStage, hHeightStage, hFiberStage, hDegreeBound26, hFinalStage⟩
theorem SuccessiveGeometricImplications.analytic_inputs (o : SuccessiveGeometricImplications) (G : GeometricAndArithmeticHypotheses) : hasModularRealizations :=
  have h0 := o.multiplicity_degree_bound_of_inputs G (o.flipFirstBlock G) (o.reducedPoly G) (o.parameterFiber G)
  have h1 := o.disc_transcendence_of_inputs G (o.flipFirstBlock G) (o.reducedPoly G) (o.parameterFiber G) h0
  have h2 := o.exceptional_locus_of_inputs G (o.flipFirstBlock G) (o.reducedPoly G) (o.parameterFiber G) h0 h1
  have h3 := o.final_statement_of_inputs2 G (o.flipFirstBlock G) (o.reducedPoly G) (o.parameterFiber G) h0 h1 h2
  ⟨h0, h1, h2, h3⟩
theorem SuccessiveGeometricImplications.periodLinearMap (o : SuccessiveGeometricImplications) (G : GeometricAndArithmeticHypotheses) : OptimalSubvarietyHypotheses :=
  have h0 := o.thetaPreOf G (o.flipFirstBlock G) (o.reducedPoly G) (o.parameterFiber G) (o.analytic_inputs G)
  have h1 := o.analytic_family_statement_of_inputs G (o.flipFirstBlock G) (o.reducedPoly G) (o.parameterFiber G) (o.analytic_inputs G) h0
  have h2 := o.bounded_theta_comparison_of_inputs G (o.flipFirstBlock G) (o.reducedPoly G) (o.parameterFiber G) (o.analytic_inputs G) h0 h1
  have h3 := o.entropyOf G (o.flipFirstBlock G) (o.reducedPoly G) (o.parameterFiber G) (o.analytic_inputs G) h0 h1 h2
  have h4 := o.finiteEntropyOf G (o.flipFirstBlock G) (o.reducedPoly G) (o.parameterFiber G) (o.analytic_inputs G) h0 h1 h2 h3
  have h5 := o.adaptedPreOf G (o.flipFirstBlock G) (o.reducedPoly G) (o.parameterFiber G) (o.analytic_inputs G) h0 h1 h2 h3 h4
  have h6 := o.adaptedMidOf G (o.flipFirstBlock G) (o.reducedPoly G) (o.parameterFiber G) (o.analytic_inputs G) h0 h1 h2 h3 h4 h5
  have h7 := o.adaptedEstOf G (o.flipFirstBlock G) (o.reducedPoly G) (o.parameterFiber G) (o.analytic_inputs G) h0 h1 h2 h3 h4 h5 h6
  have hDepthBound5 := o.uniformityOf G (o.flipFirstBlock G) (o.reducedPoly G) (o.parameterFiber G) (o.analytic_inputs G) h0 h1 h2 h3 h4 h5 h6 h7
  have hDegBound19 := o.finitenessOf G (o.flipFirstBlock G) (o.reducedPoly G) (o.parameterFiber G) (o.analytic_inputs G) h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5
  have hGrowthStage := o.orbitBoundOf G (o.flipFirstBlock G) (o.reducedPoly G) (o.parameterFiber G) (o.analytic_inputs G) h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19
  have hEmbedStage := o.orbitCountOf G (o.flipFirstBlock G) (o.reducedPoly G) (o.parameterFiber G) (o.analytic_inputs G) h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage
  have h12 := o.finalOf G (o.flipFirstBlock G) (o.reducedPoly G) (o.parameterFiber G) (o.analytic_inputs G) h0 h1 h2 h3 h4 h5 h6 h7 hDepthBound5 hDegBound19 hGrowthStage hEmbedStage
  ⟨h0, h1, h2, h3, h4, h5, h6, h7, hDepthBound5, hDegBound19, hGrowthStage, hEmbedStage, h12⟩
theorem mixed_and_jacobi_optimality (o : SuccessiveGeometricImplications) (G : GeometricAndArithmeticHypotheses) (a : auxiliaryForms → Inputs2 → factorization3 → hasModularRealizations → OptimalSubvarietyHypotheses → LargeGaloisOrbitStatement everyAtom) : MixedOptimalityStatement ∧ JacobiOptimalityStatement :=
  have w := o.periodLinearMap G
  have s := (o.flipFirstBlock G).projectorRealization
  have z := w.finiteness3 _ s (w.hLengthStep _ s (a (o.flipFirstBlock G) (o.reducedPoly G) (o.parameterFiber G) (o.analytic_inputs G) w))
  ⟨w.orbitBound z, w.orbitCount (finiteness_restrict_to_diagonal_unipotent z)⟩
theorem jacobi_optimality_of_unipotent (o : SuccessiveGeometricImplications) (G : GeometricAndArithmeticHypotheses) (s : SchemeClassClosureProperties IsDiagonalUnipotentClass) (a : LargeGaloisOrbitStatement IsDiagonalUnipotentClass) : JacobiOptimalityStatement :=
  (o.periodLinearMap G).orbitCount ((o.periodLinearMap G).finiteness3 _ s ((o.periodLinearMap G).hLengthStep _ s a))
end MixedShimura2
