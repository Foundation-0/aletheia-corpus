import ZilberPink.Siegel.AxSchanuel.Assembly.PolynomialGrowth
import ZilberPink.Siegel.AxSchanuel.Assembly.FixedPart
import ZilberPink.Siegel.AxSchanuel.Assembly.AlgebraicFrame
import ZilberPink.Siegel.AxSchanuel.Assembly.KeyLemmas
import ZilberPink.Siegel.AxSchanuel.Assembly.AlgebraicFunctions
import ZilberPink.Siegel.AxSchanuel.AnalyticSections
import ZilberPink.Siegel.AxSchanuel.LocalAnalysis.InjectiveDerivative
import ZilberPink.Siegel.AxSchanuel.LocalAnalysis.LineRestriction
import ZilberPink.Siegel.AxSchanuel.LocalAnalysis.SecondDerivative
import ZilberPink.Siegel.AxSchanuel.Lemmas.LieAlgebra.RationalSpan
import ZilberPink.Siegel.AxSchanuel.Lemmas.LieAlgebra.RationalFunctionals
import ZilberPink.Siegel.AxSchanuel.Lemmas.LieAlgebra.AdjointSpan
import ZilberPink.Siegel.AxSchanuel.Lemmas.LieAlgebra.RealSpan
import ZilberPink.Siegel.AxSchanuel.Lemmas.LieAlgebra.DerivedAlgebra
import ZilberPink.Siegel.AxSchanuel.Lemmas.LieAlgebra.ConstantRank
import ZilberPink.Siegel.AxSchanuel.Lemmas.LieAlgebra.AnticommutingSubspace
import ZilberPink.Siegel.AxSchanuel.Lemmas.LieAlgebra.AnticommutingIdeal
import ZilberPink.Siegel.AxSchanuel.Lemmas.LogarithmicDerivative.LinearSystemUniqueness
import ZilberPink.Siegel.AxSchanuel.Lemmas.LogarithmicDerivative.LieSpan
import ZilberPink.Siegel.AxSchanuel.Lemmas.LogarithmicDerivative.MaurerCartan
import ZilberPink.Siegel.AxSchanuel.Lemmas.LogarithmicDerivative.NashFrame
import ZilberPink.Siegel.AxSchanuel.Lemmas.LogarithmicDerivative.SpanAlongArc
import ZilberPink.Siegel.AxSchanuel.Lemmas.LogarithmicDerivative.Conjugation
import ZilberPink.Siegel.AxSchanuel.Lemmas.LogarithmicDerivative.ConstantBlockDirections
import ZilberPink.Siegel.AxSchanuel.Lemmas.LogarithmicDerivative.LinearRelation
import ZilberPink.Siegel.AxSchanuel.Lemmas.Covering.SolutionSheets
import ZilberPink.Siegel.AxSchanuel.Lemmas.Covering.LocalSections
import ZilberPink.Siegel.AxSchanuel.Lemmas.Covering.BoundedSolutions
import ZilberPink.Siegel.AxSchanuel.Lemmas.Covering.FiniteSheets
import ZilberPink.Siegel.AxSchanuel.Lemmas.Covering.ConnectedComponents
import ZilberPink.Siegel.AxSchanuel.Lemmas.SiegelSpace.AdjointRepresentation
import ZilberPink.Siegel.AxSchanuel.Lemmas.SiegelSpace.BlockDiagonalRepresentation
import ZilberPink.Siegel.AxSchanuel.Lemmas.SiegelSpace.ComplexStructure
import ZilberPink.Siegel.AxSchanuel.Lemmas.SiegelSpace.SymplecticAction
import ZilberPink.Siegel.AxSchanuel.Lemmas.SiegelSpace.ActionOnSymmetricMatrices
import ZilberPink.Siegel.AxSchanuel.Lemmas.SiegelSpace.Equivariance
import ZilberPink.Siegel.AxSchanuel.Lemmas.SiegelSpace.ComplexStructureDerivative
import ZilberPink.Siegel.AxSchanuel.Lemmas.Subharmonic.GramDeterminantLaplacian
import ZilberPink.Siegel.AxSchanuel.Lemmas.Subharmonic.SecondOrderPositivity
import ZilberPink.Siegel.AxSchanuel.Lemmas.Subharmonic.Liouville
import ZilberPink.Siegel.AxSchanuel.Lemmas.Subharmonic.ComplexStructureGrowth
import ZilberPink.Siegel.AxSchanuel.Lemmas.Subharmonic.IntegerBases
import ZilberPink.Siegel.AxSchanuel.Lemmas.Subharmonic.LogDeterminant
import ZilberPink.Siegel.AxSchanuel.Lemmas.Subharmonic.LogarithmicGrowth
import ZilberPink.Siegel.AxSchanuel.Lemmas.Subharmonic.FibreMaximum
import ZilberPink.Siegel.AxSchanuel.Lemmas.Subharmonic.LevelSetSection
import ZilberPink.Siegel.AxSchanuel.Lemmas.Subharmonic.ComplexStructureConstancy
import ZilberPink.Siegel.AxSchanuel.Lemmas.Nash.IdentityTheorems
import ZilberPink.Siegel.AxSchanuel.Lemmas.Nash.NondegenerateRelation
import ZilberPink.Siegel.AxSchanuel.Lemmas.Nash.AlgebraicRoots
import ZilberPink.Siegel.AxSchanuel.Lemmas.Nash.MaximalIndependentSubfamily
import ZilberPink.Siegel.AxSchanuel.Lemmas.Nash.SeparableEquations
import ZilberPink.Siegel.AxSchanuel.Lemmas.Nash.Derivatives
import ZilberPink.Siegel.AxSchanuel.Lemmas.Nash.IndependentCoordinates
import ZilberPink.Siegel.AxSchanuel.Lemmas.Nash.RootSections
import ZilberPink.Siegel.AxSchanuel.Lemmas.Nash.ChartExistence
import ZilberPink.Siegel.AxSchanuel.Lemmas.Nash.ChartData
import ZilberPink.Siegel.AxSchanuel.Lemmas.Nash.ChartMatrix
import ZilberPink.Siegel.AxSchanuel.Lemmas.Monodromy.StableSubspaces
import ZilberPink.Siegel.AxSchanuel.Lemmas.Monodromy.Commutators
import ZilberPink.Siegel.AxSchanuel.Lemmas.Monodromy.Propagation
import ZilberPink.Siegel.AxSchanuel.ThetaModel.VanishingProduct
import ZilberPink.Siegel.AxSchanuel.ThetaModel.ClosurePoints
import ZilberPink.Siegel.AxSchanuel.ThetaModel.SectionInClosedSet
import ZilberPink.Siegel.AxSchanuel.ThetaModel.ThetaForms
import ZilberPink.Siegel.AxSchanuel.ThetaModel.PrimeIdeal
import ZilberPink.Siegel.AxSchanuel.ThetaModel.SymplecticLieAlgebra
import ZilberPink.Siegel.AxSchanuel.ThetaModel.ExponentialSums
import ZilberPink.Siegel.AxSchanuel.ThetaModel.ThetaSeries
import ZilberPink.Siegel.AxSchanuel.ThetaModel.ThetaModerateGrowth
import ZilberPink.Siegel.AxSchanuel.ThetaModel.RationalPointsVanishing
import ZilberPink.Siegel.AxSchanuel.ThetaModel.ModerateGrowthAlgebra
import ZilberPink.Siegel.AxSchanuel.ThetaModel.ComplexStructureBounds
import ZilberPink.Siegel.AxSchanuel.ThetaModel.CharacteristicShift
import ZilberPink.Siegel.AxSchanuel.ThetaModel.TransformationLaw
import ZilberPink.Siegel.AxSchanuel.ThetaModel.FirstMomentsSpan
import ZilberPink.Siegel.AxSchanuel.ThetaModel.FirstMomentMatrix
import ZilberPink.Siegel.AxSchanuel.ThetaModel.ThetaConstantWeight
import ZilberPink.Siegel.AxSchanuel.ThetaModel.Uniformisation
import ZilberPink.Siegel.AxSchanuel.ThetaModel.LocalCoordinates
import ZilberPink.Siegel.AxSchanuel.AlgebraicFunctions.Dependence
import ZilberPink.Siegel.AxSchanuel.AlgebraicFunctions.Ring
import ZilberPink.Siegel.ThetaNullArithmetic.Main
import ZilberPink.Siegel.ThetaHeightComparison.Conjugate
import ZilberPink.Siegel.ThetaHeightComparison.FullDimension
import ZilberPink.Siegel.ThetaHeightComparison.Height
import ZilberPink.Siegel.GenusDoubling.EquationsAndMarkings
import ZilberPink.Siegel.GenusDoubling.DistinctEmbeddings
import ZilberPink.Siegel.PointCounting.Main
import ZilberPink.Siegel.GaloisAction.Main
import ZilberPink.Siegel.HeightBound.Fractions.Equations
import ZilberPink.Siegel.HeightBound.Fractions.FractionField
import ZilberPink.Siegel.HeightBound.Fractions.Openness
import ZilberPink.Siegel.HeightBound.Orbits.OrbitsAndPlaces
import ZilberPink.Siegel.HeightBound.Orbits.ModelCovering
import ZilberPink.Siegel.HeightBound.Orbits.CuspOrders
import ZilberPink.Siegel.HeightBound.Classes.OneClass
import ZilberPink.Siegel.HeightBound.Classes.Height
import ZilberPink.Siegel.HeightBound.Classes.HeightBound
import ZilberPink.Siegel.HeightBound.Classes.LevelFieldPlaces
import ZilberPink.Siegel.HeightBound.Classes.AllClasses
import ZilberPink.Siegel.HeightBound.GenericPoint.Averaging
import ZilberPink.Siegel.HeightBound.GenericPoint.Geometry
import ZilberPink.Siegel.HeightBound.GenericPoint.ConjugatesUnderCovering
import ZilberPink.Siegel.HeightBound.Branches.RationalPoints
import ZilberPink.Siegel.HeightBound.Branches.FunctionsAlongBranch
import ZilberPink.Siegel.HeightBound.Branches.BranchPlace
import ZilberPink.Siegel.HeightBound.Branches.Limits
import ZilberPink.Siegel.WeaklySpecial.CuspHalfLines
import ZilberPink.Siegel.WeaklySpecial.ZariskiDenseImage
import ZilberPink.Siegel.WeaklySpecial.Cone.ZariskiClosure
import ZilberPink.Siegel.WeaklySpecial.PointsOffTranslates
import ZilberPink.Siegel.WeaklySpecial.TightAlgebras
import ZilberPink.Siegel.WeaklySpecial.HodgeFiltration
import ZilberPink.Siegel.WeaklySpecial.CMDensity
import ZilberPink.Siegel.WeaklySpecial.CMIsolated
import ZilberPink.Siegel.WeaklySpecial.GoodLevels
import ZilberPink.Siegel.GaloisConjugation.Main
import ZilberPink.Siegel.GaloisAction.Degree
import ZilberPink.Siegel.GaloisAction.Part03
import ZilberPink.Siegel.SpecialSubvarieties.WeaklySpecialAlgebraic
import ZilberPink.Siegel.SpecialSubvarieties.DomainStabiliser
import ZilberPink.Siegel.SpecialSubvarieties.FixedVectorsModFour
import ZilberPink.Siegel.SpecialSubvarieties.JacobianNonsingularZeros
import ZilberPink.Siegel.SpecialSubvarieties.ThetaModel
import ZilberPink.Siegel.SpecialSubvarieties.ModularFormNorm
import ZilberPink.Siegel.SpecialSubvarieties.FormPowers
import ZilberPink.Siegel.SpecialSubvarieties.ThetaZeroSetsClosed
import ZilberPink.Siegel.SpecialSubvarieties.ModularZeroSets
import ZilberPink.Siegel.SpecialSubvarieties.CongruenceQuotient
import ZilberPink.Siegel.SpecialSubvarieties.ThetaGaloisConjugates
import ZilberPink.Siegel.SpecialSubvarieties.StabiliserSpecialSets
import ZilberPink.Siegel.SpecialSubvarieties.ArcCoordinates
import ZilberPink.Siegel.SpecialSubvarieties.RankBound
import ZilberPink.Siegel.SpecialSubvarieties.DiscTranscendenceDegree
import ZilberPink.Siegel.SpecialSubvarieties.PointLinearAlgebra
import ZilberPink.Siegel.SpecialSubvarieties.ArcSubvariety
import ZilberPink.Siegel.SpecialSubvarieties.JumpInvariance
import ZilberPink.Siegel.SpecialSubvarieties.JumpFromCounting
import ZilberPink.Siegel.SpecialSubvarieties.ThetaUniformBound
import ZilberPink.Siegel.SpecialSubvarieties.GoodLevelSpecialSets
import ZilberPink.Siegel.ProjectiveModels.ComplexAutomorphisms
import ZilberPink.Siegel.ProjectiveModels.Conjugates
import ZilberPink.Siegel.ProjectiveModels.PrimeGenericPoints
import ZilberPink.Siegel.ProjectiveModels.PrimeRank
import ZilberPink.Siegel.ProjectiveModels.AffineChart
import ZilberPink.Siegel.ProjectiveModels.FieldOfDefinition
import ZilberPink.Siegel.ProjectiveModels.DimensionRank
import ZilberPink.Siegel.ProjectiveModels.NoetherianZeroSets
import ZilberPink.Siegel.ProjectiveModels.AtypicalOptimal
import ZilberPink.Siegel.ProjectiveModels.SubfieldRelations
import ZilberPink.Siegel.ProjectiveModels.Loci
import ZilberPink.Siegel.ProjectiveModels.SpecialConjugation
import ZilberPink.Siegel.ProjectiveModels.SpecialComplexity
import ZilberPink.Siegel.ProjectiveModels.FiniteSpecialSets
import ZilberPink.Siegel.ProjectiveModels.GenericNoJump
import ZilberPink.Siegel.ProjectiveModels.FiniteOrbitQuotient
import ZilberPink.Siegel.ProjectiveModels.HomomorphismExtension
import ZilberPink.Siegel.ProjectiveModels.BoundedDegreeSpecialisation
import ZilberPink.Siegel.ProjectiveModels.OptimalFiniteness
import ZilberPink.Siegel.ProjectiveModels.CorrespondenceTransport
import ZilberPink.Siegel.IdealDenominators.PerfectIdealDenominator
import ZilberPink.Siegel.AuxiliaryFunction.Main
import ZilberPink.MumfordTateComplexity.PeriodTheorem.Assembly
import ZilberPink.MumfordTateComplexity.PeriodTheorem.Fields.Part02

set_option autoImplicit false
namespace SiegelZilberPinkAssembly

structure Open : Prop where

theorem red_of_open (_o : Open) : SiegelZilberPink.SiegelReductionExists :=
  SiegelZilberPink.Bridge.red_holds
theorem goodLevelOfParts_of_open (_o : Open) : SiegelZilberPink.GoodLevelOfParts :=
  SiegelZilberPink.goodLevelOfParts_holds
theorem base_of_open (_o : Open) : SiegelZilberPink.ThetaBaseExists :=
  SiegelZilberPink.Bridge.base_holds
theorem siegelSpace_lemma_1 (_o : Open) : SiegelZilberPink.A1 :=
  SiegelZilberPink.A1_holds
theorem goodLevelExists_of_open (o : Open) : SiegelZilberPink.GoodLevelExists :=
  goodLevelOfParts_of_open o (base_of_open o) (red_of_open o) (siegelSpace_lemma_1 o)
theorem complex_structure_properties_of_open (_o : Open) : SiegelZilberPink.L1 :=
  SiegelZilberPink.L1_holds
theorem rational_symplectic_action_properties_of_open (_o : Open) : SiegelZilberPink.L2 :=
  SiegelZilberPink.L2_holds
theorem thetaPointConjugation_of_open (_o : Open) : SiegelZilberPink.ThetaPointConjugation :=
  SiegelZilberPink.Bridge.thetaPointConjugation_holds
theorem galoisMarkingExists_of_open (o : Open) : SiegelZilberPink.GaloisMarkingExists :=
  SiegelZilberPink.ThetaGaloisAction.galoisMarkingExists_of_thetaPointConjugation (complex_structure_properties_of_open o) (rational_symplectic_action_properties_of_open o) (base_of_open o) (thetaPointConjugation_of_open o)
theorem axSchanuel_of_parts₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.AS_of :=
  SiegelZilberPink.AxSchanuelOnArc.axSchanuel_implication
theorem axSchanuel_lemma_2 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.J2 :=
  SiegelZilberPink.AxSchanuelOnArc.J2_holds
theorem axSchanuel_lemma_7 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.A1d :=
  SiegelZilberPink.AxSchanuelOnArc.realSpan_lieSubalgebra_commutator_closed
theorem axSchanuel_implication_60 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.T3_of :=
  SiegelZilberPink.AxSchanuelOnArc.T3_of_holds
theorem axSchanuel_lemma_1 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.J1 :=
  SiegelZilberPink.AxSchanuelOnArc.J1_holds
theorem axSchanuel_implication_3 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.J3_of :=
  SiegelZilberPink.AxSchanuelOnArc.J3_of_holds
theorem axSchanuel_lemma_11 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.U1 :=
  SiegelZilberPink.AxSchanuelOnArc.U1_holds
theorem axSchanuel_lemma_3 (o : Open) : SiegelZilberPink.AxSchanuelOnArc.J3 :=
  axSchanuel_implication_3 o (axSchanuel_lemma_11 o) (axSchanuel_lemma_1 o) (axSchanuel_lemma_2 o)
theorem axSchanuel_lemma_9 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.ProjectionTraceContinuousIntegral :=
  SiegelZilberPink.AxSchanuelOnArc.projectionTraceContinuousIntegral_holds
theorem axSchanuel_lemma_60 (o : Open) : SiegelZilberPink.AxSchanuelOnArc.T3 :=
  axSchanuel_implication_60 o (axSchanuel_lemma_1 o) (axSchanuel_lemma_3 o) (axSchanuel_lemma_9 o)
theorem galoisMarkingComposition_of_open (o : Open) : SiegelZilberPink.GaloisMarkingComposition :=
  SiegelZilberPink.ThetaGaloisAction.galoisMarkingComposition_holds_of_lemmas (complex_structure_properties_of_open o) (rational_symplectic_action_properties_of_open o)
theorem theta_properties_at_good_level (_o : Open) : SiegelZilberPink.A2 :=
  SiegelZilberPink.A2_holds
theorem siegelSpace_lemma_7 (_o : Open) : SiegelZilberPink.A7 :=
  SiegelZilberPink.cone_vanishingIdeal_isPrime
theorem properOffBoundary_of_open (_o : Open) : SiegelZilberPink.PropernessOffBoundary :=
  SiegelZilberPink.properOffBoundary_holds
theorem symplecticActionOfMatrixCalculus_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.SymplecticActionOfMatrixCalculus :=
  SiegelZilberPink.AxSchanuelOnArc.symplecticActionOfMatrixCalculus_holds
theorem axSchanuel_symplecticAction (o : Open) : SiegelZilberPink.AxSchanuelOnArc.J2g :=
  symplecticActionOfMatrixCalculus_holds₂ o (axSchanuel_lemma_11 o)
theorem axSchanuel_lemma_4 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.MemRealSpanIffRationalDuals :=
  SiegelZilberPink.AxSchanuelOnArc.memRealSpanIffRationalDuals_holds
theorem axSchanuel_lemma_5 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.A1b :=
  SiegelZilberPink.AxSchanuelOnArc.rational_functional_commutator_identity
theorem siegelEvaluationKernelImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.SiegelEvaluationKernelImplication :=
  SiegelZilberPink.AxSchanuelOnArc.siegelEvaluationKernelImplication_holds
theorem axSchanuel_siegelEvaluationKernel (o : Open) : SiegelZilberPink.AxSchanuelOnArc.SiegelEvaluationKernelLemma :=
  siegelEvaluationKernelImplication_holds₂ o (axSchanuel_lemma_1 o)
theorem axSchanuel_lemma_45 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.N0 :=
  SiegelZilberPink.AxSchanuelOnArc.R.n0_holds
theorem axSchanuel_lemma_13 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.M0a :=
  SiegelZilberPink.AxSchanuelOnArc.analyticAt_exponential_sum
theorem thetaSeriesAnalyticImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.ThetaSeriesAnalyticImplication :=
  SiegelZilberPink.AxSchanuelOnArc.thetaSeriesAnalyticImplication_holds
theorem thetaModerateGrowthImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.ThetaModerateGrowthImplication :=
  SiegelZilberPink.AxSchanuelOnArc.thetaModerateGrowthImplication_holds
theorem axSchanuel_lemma_14 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.M0d :=
  SiegelZilberPink.AxSchanuelOnArc.analytic_eq_zero_of_rational_points
theorem moderateGrowthAlgebraImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.ModerateGrowthAlgebraImplication :=
  SiegelZilberPink.AxSchanuelOnArc.moderateGrowthAlgebraImplication_holds
theorem complexStructureBoundsImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.ComplexStructureBoundsImplication :=
  SiegelZilberPink.AxSchanuelOnArc.complexStructureBoundsImplication_holds
theorem axSchanuel_lemma_15 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.M1a :=
  SiegelZilberPink.AxSchanuelOnArc.theta_moment_invariant_characteristic_shift
theorem thetaTransformationLawImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.ThetaTransformationLawImplication :=
  SiegelZilberPink.AxSchanuelOnArc.thetaTransformationLawImplication_holds
theorem firstMomentsSpanImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.FirstMomentsSpanImplication :=
  SiegelZilberPink.AxSchanuelOnArc.firstMomentsSpanImplication_holds
theorem firstMomentMatrixImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.FirstMomentMatrixImplication :=
  SiegelZilberPink.AxSchanuelOnArc.firstMomentMatrixImplication_holds
theorem thetaConstantWeightImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.ThetaConstantWeightImplication :=
  SiegelZilberPink.AxSchanuelOnArc.thetaConstantWeightImplication_holds
theorem axSchanuel_implication_17 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.M3_of :=
  SiegelZilberPink.AxSchanuelOnArc.M3_of_holds
theorem axSchanuel_implication_16 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.M2_of :=
  SiegelZilberPink.AxSchanuelOnArc.M2_of_holds
theorem fullSymplecticOfParts_of_open (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.FullSymplecticOfParts :=
  SiegelZilberPink.AxSchanuelOnArc.fullSymplecticOfParts_holds
theorem axSchanuel_implication_18 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.M4_of :=
  SiegelZilberPink.AxSchanuelOnArc.M4_of_holds
theorem axSchanuel_implication_19 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.M5_of :=
  SiegelZilberPink.AxSchanuelOnArc.M5_of_holds
theorem axSchanuel_implication_23 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.M7_of :=
  SiegelZilberPink.AxSchanuelOnArc.M7_of_holds
theorem axSchanuel_implication_20 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.M6a_of :=
  SiegelZilberPink.AxSchanuelOnArc.M6a_of_holds
theorem axSchanuel_implication_21 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.M6b_of :=
  SiegelZilberPink.AxSchanuelOnArc.M6b_of_holds
theorem axSchanuel_implication_22 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.M6c_of :=
  SiegelZilberPink.AxSchanuelOnArc.M6c_of_holds
theorem connOfParts_of_open (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.ThetaConnectionExistsOfParts :=
  SiegelZilberPink.AxSchanuelOnArc.conn_of_parts_holds
theorem conn_of_open (o : Open) : SiegelZilberPink.AxSchanuelOnArc.ThetaConnectionExists :=
  (SiegelZilberPink.AxSchanuelOnArc.conn_and_M2_and_M0c_of_parts (galoisMarkingComposition_of_open o) (goodLevelExists_of_open o) (theta_properties_at_good_level o) (siegelSpace_lemma_7 o) (properOffBoundary_of_open o) (axSchanuel_lemma_11 o) (axSchanuel_lemma_1 o) (axSchanuel_lemma_2 o) (axSchanuel_symplecticAction o) (axSchanuel_lemma_3 o) (axSchanuel_lemma_4 o) (axSchanuel_lemma_5 o) (axSchanuel_siegelEvaluationKernel o) (axSchanuel_lemma_45 o) (axSchanuel_lemma_13 o) (thetaSeriesAnalyticImplication_holds₂ o) (thetaModerateGrowthImplication_holds₂ o) (axSchanuel_lemma_14 o) (moderateGrowthAlgebraImplication_holds₂ o) (complexStructureBoundsImplication_holds₂ o) (axSchanuel_lemma_15 o) (thetaTransformationLawImplication_holds₂ o) (firstMomentsSpanImplication_holds₂ o) (firstMomentMatrixImplication_holds₂ o) (thetaConstantWeightImplication_holds₂ o) (axSchanuel_implication_17 o) (axSchanuel_implication_16 o) (fullSymplecticOfParts_of_open o) (axSchanuel_implication_18 o) (axSchanuel_implication_19 o) (axSchanuel_implication_23 o) (axSchanuel_implication_20 o) (axSchanuel_implication_21 o) (axSchanuel_implication_22 o) (connOfParts_of_open o)).1
theorem axSchanuel_implication_12 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.U2_of :=
  SiegelZilberPink.AxSchanuelOnArc.U2_of_holds
theorem complexStructureDerivativeImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.ComplexStructureDerivativeImplication :=
  SiegelZilberPink.AxSchanuelOnArc.complexStructureDerivativeImplication_holds
theorem adjointHodgeRepImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.AdjointHodgeRepImplication :=
  SiegelZilberPink.AxSchanuelOnArc.adjointHodgeRepImplication_holds
theorem axSchanuel_sum_lemma (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.BlockDiagonalHodgeRep :=
  SiegelZilberPink.AxSchanuelOnArc.blockDiagonalHodgeRep_holds
theorem axSchanuel_lemma_24 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.K1a :=
  SiegelZilberPink.AxSchanuelOnArc.projection_second_order_positivity
theorem axSchanuel_implication_25 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.K1_of :=
  SiegelZilberPink.AxSchanuelOnArc.K1_of_holds
theorem axSchanuel_lemma_26 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.K2a :=
  SiegelZilberPink.AxSchanuelOnArc.K2a_holds
theorem axSchanuel_implication_27 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.K2_of :=
  SiegelZilberPink.AxSchanuelOnArc.K2_of_holds
theorem axSchanuel_lemma_28 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.K3a :=
  SiegelZilberPink.AxSchanuelOnArc.schwarzPick_upperHalfPlane_bounds
theorem axSchanuel_implication_29 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.ComplexStructureGrowthOfSchwarzPick :=
  SiegelZilberPink.AxSchanuelOnArc.complexStructureGrowthOfSchwarzPick_holds
theorem axSchanuel_lemma_70 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.C2o :=
  SiegelZilberPink.AxSchanuelOnArc.nonvanishing_locus_connected
theorem axSchanuel_implication_42 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.C2b_of :=
  SiegelZilberPink.AxSchanuelOnArc.H.covering_surjective_implication
theorem axSchanuel_implication_43 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.C2c_of :=
  SiegelZilberPink.AxSchanuelOnArc.H.C2c_of_holds
theorem axSchanuel_implication_44 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.C2d_of :=
  SiegelZilberPink.AxSchanuelOnArc.H.C2d_of_holds
theorem axSchanuel_implication_68 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.C2e_of :=
  SiegelZilberPink.AxSchanuelOnArc.H.covering_lifting_implication
theorem axSchanuel_lemma_30 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.K4a :=
  SiegelZilberPink.AxSchanuelOnArc.exists_integer_basis_matrix_addSubgroup
theorem axSchanuel_implication_31 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.SiegelLogDetVariationImplication :=
  SiegelZilberPink.AxSchanuelOnArc.siegelLogDetVariationImplication_holds
theorem logarithmicGrowthImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.LogarithmicGrowthImplication :=
  SiegelZilberPink.AxSchanuelOnArc.logarithmicGrowthImplication_holds
theorem fibreMaximumConstantImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.FibreMaximumConstantImplication :=
  SiegelZilberPink.AxSchanuelOnArc.fibreMaximumConstantImplication_holds
theorem axSchanuel_lemma_32 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.K4e :=
  SiegelZilberPink.AxSchanuelOnArc.levelSet_contains_holomorphic_section
theorem complexStructureConstancyImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.ComplexStructureConstancyImplication :=
  SiegelZilberPink.AxSchanuelOnArc.complexStructureConstancyImplication_holds
theorem axSchanuel_implication_33 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.K4_of :=
  SiegelZilberPink.AxSchanuelOnArc.K4_of_holds
theorem axSchanuel_implication_34 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.K5_of :=
  SiegelZilberPink.AxSchanuelOnArc.K5_of_holds
theorem axSchanuel_lemma_6 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.A1c :=
  SiegelZilberPink.AxSchanuelOnArc.rational_adjoint_span_lieSubalgebra
theorem monOfParts_of_open (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.MonodromyAlgebraOfParts :=
  SiegelZilberPink.AxSchanuelOnArc.mon_of_parts_holds
theorem mon_of_open (o : Open) : SiegelZilberPink.AxSchanuelOnArc.MonodromyAlgebraOfCovering :=
  SiegelZilberPink.AxSchanuelOnArc.mon_of_parts (axSchanuel_lemma_11 o) (axSchanuel_implication_12 o) (axSchanuel_lemma_1 o) (axSchanuel_lemma_2 o) (symplecticActionOfMatrixCalculus_holds₂ o) (axSchanuel_implication_3 o) (complexStructureDerivativeImplication_holds₂ o) (adjointHodgeRepImplication_holds₂ o) (axSchanuel_sum_lemma o) (axSchanuel_lemma_24 o) (axSchanuel_implication_25 o) (axSchanuel_lemma_26 o) (axSchanuel_implication_27 o) (axSchanuel_lemma_28 o) (axSchanuel_implication_29 o) (axSchanuel_lemma_70 o) (axSchanuel_implication_42 o) (axSchanuel_implication_43 o) (axSchanuel_implication_44 o) (axSchanuel_implication_68 o) (axSchanuel_lemma_30 o) (axSchanuel_implication_31 o) (logarithmicGrowthImplication_holds₂ o) (fibreMaximumConstantImplication_holds₂ o) (axSchanuel_lemma_32 o) (complexStructureConstancyImplication_holds₂ o) (axSchanuel_implication_33 o) (axSchanuel_implication_34 o) (axSchanuel_lemma_4 o) (axSchanuel_lemma_5 o) (axSchanuel_lemma_6 o) (monOfParts_of_open o)
theorem axSchanuel_lemma_35 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.C0 :=
  SiegelZilberPink.AxSchanuelOnArc.C0_holds
theorem axSchanuel_lemma_36 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.C0i :=
  SiegelZilberPink.AxSchanuelOnArc.analytic_inverse_function_theorem
theorem axSchanuel_implication_37 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.C1a_of :=
  SiegelZilberPink.AxSchanuelOnArc.local_holomorphic_section_implication
theorem axSchanuel_lemma_38 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.C1b :=
  SiegelZilberPink.AxSchanuelOnArc.exists_compact_meeting_solution_orbits
theorem axSchanuel_implication_39 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.C1c_of :=
  SiegelZilberPink.AxSchanuelOnArc.finite_local_sheets_implication
theorem axSchanuel_implication_40 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.C1_of :=
  SiegelZilberPink.AxSchanuelOnArc.C1_of_holds
theorem axSchanuel_implication_41 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.C2a_of :=
  SiegelZilberPink.AxSchanuelOnArc.covering_connectedComponent_implication
theorem axSchanuel_lemma_8 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.A3 :=
  SiegelZilberPink.AxSchanuelOnArc.anticommuting_mem_derived_span
theorem axSchanuel_lemma_46 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.N1 :=
  SiegelZilberPink.AxSchanuelOnArc.N1_holds
theorem nondegenerateRelationImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.NondegenerateRelationImplication :=
  SiegelZilberPink.AxSchanuelOnArc.nondegenerateRelationImplication_holds
theorem algebraicRootImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.AlgebraicRootImplication :=
  SiegelZilberPink.AxSchanuelOnArc.algebraicRootImplication_holds
theorem axSchanuel_lemma_47 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.N3a :=
  SiegelZilberPink.AxSchanuelOnArc.exists_maximal_algebraicIndependent_subfamily
theorem axSchanuel_lemma_48 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.N3b :=
  SiegelZilberPink.AxSchanuelOnArc.exists_separable_equations_dvd_pow
theorem nashDerivativeImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.NashDerivativeImplication :=
  SiegelZilberPink.AxSchanuelOnArc.nashDerivativeImplication_holds
theorem axSchanuel_implication_49 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.N5_of :=
  SiegelZilberPink.AxSchanuelOnArc.independent_coordinates_implication
theorem axSchanuel_implication_50 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.N6a_of :=
  SiegelZilberPink.AxSchanuelOnArc.root_sections_implication
theorem axSchanuel_implication_51 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.N6b_of :=
  SiegelZilberPink.AxSchanuelOnArc.chart_existence_implication
theorem axSchanuel_implication_52 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.N6c_of :=
  SiegelZilberPink.AxSchanuelOnArc.chart_data_along_arc_implication
theorem axSchanuel_implication_53 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.N7_of :=
  SiegelZilberPink.AxSchanuelOnArc.chart_matrix_implication
theorem axSchanuel_lemma_54 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.B0 :=
  SiegelZilberPink.AxSchanuelOnArc.B0_holds
theorem maurerCartanImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.MaurerCartanImplication :=
  SiegelZilberPink.AxSchanuelOnArc.maurerCartanImplication_holds
theorem nashFrameImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.NashFrameImplication :=
  SiegelZilberPink.AxSchanuelOnArc.nashFrameImplication_holds
theorem spanAlongArcImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.SpanAlongArcImplication :=
  SiegelZilberPink.AxSchanuelOnArc.spanAlongArcImplication_holds
theorem axSchanuel_implication_55 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.B1_of :=
  SiegelZilberPink.AxSchanuelOnArc.B1_of_holds
theorem axSchanuel_implication_56 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.B2_of :=
  SiegelZilberPink.AxSchanuelOnArc.B2_of_holds
theorem axSchanuel_implication_57 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.B3a_of :=
  SiegelZilberPink.AxSchanuelOnArc.constant_block_directions_implication
theorem axSchanuel_lemma_71 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.B3b :=
  SiegelZilberPink.AxSchanuelOnArc.ev_linear_relation
theorem axSchanuel_implication_58 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.T1_of :=
  SiegelZilberPink.AxSchanuelOnArc.T1_of_holds
theorem axSchanuel_lemma_59 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.T2 :=
  SiegelZilberPink.AxSchanuelOnArc.T2_holds
theorem coreOfParts_of_open (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.GraphInOneComponentOfParts :=
  SiegelZilberPink.AxSchanuelOnArc.core_of_parts_holds
theorem axSchanuel_implication_61 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.T4_of :=
  SiegelZilberPink.AxSchanuelOnArc.T4_of_holds
theorem axSchanuelUniformisationOfParts_of_open (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.AxSchanuelUniformisationOfParts :=
  SiegelZilberPink.AxSchanuelOnArc.axSchanuelUniformisationOfParts_holds
theorem axSchanuelUniformisation_of_open (o : Open) : SiegelZilberPink.AxSchanuelOnArc.AxSchanuelUniformisation :=
  SiegelZilberPink.AxSchanuelOnArc.axSchanuelUniformisation_of_parts (mon_of_open o) (axSchanuel_lemma_11 o) (axSchanuel_implication_12 o) (axSchanuel_lemma_1 o) (axSchanuel_lemma_2 o) (symplecticActionOfMatrixCalculus_holds₂ o) (axSchanuel_implication_3 o) (axSchanuel_lemma_35 o) (axSchanuel_lemma_36 o) (axSchanuel_implication_37 o) (axSchanuel_lemma_38 o) (axSchanuel_implication_39 o) (axSchanuel_implication_40 o) (axSchanuel_implication_41 o) (axSchanuel_implication_43 o) (axSchanuel_lemma_6 o) (axSchanuel_lemma_7 o) (axSchanuel_lemma_8 o) (axSchanuel_lemma_9 o) (siegelEvaluationKernelImplication_holds₂ o) (axSchanuel_lemma_45 o) (axSchanuel_lemma_46 o) (nondegenerateRelationImplication_holds₂ o) (algebraicRootImplication_holds₂ o) (axSchanuel_lemma_47 o) (axSchanuel_lemma_48 o) (nashDerivativeImplication_holds₂ o) (axSchanuel_implication_49 o) (axSchanuel_implication_50 o) (axSchanuel_implication_51 o) (axSchanuel_implication_52 o) (axSchanuel_implication_53 o) (axSchanuel_lemma_54 o) (maurerCartanImplication_holds₂ o) (nashFrameImplication_holds₂ o) (spanAlongArcImplication_holds₂ o) (axSchanuel_implication_55 o) (axSchanuel_implication_56 o) (axSchanuel_implication_57 o) (axSchanuel_lemma_71 o) (axSchanuel_implication_58 o) (axSchanuel_lemma_59 o) (axSchanuel_implication_60 o) (coreOfParts_of_open o) (axSchanuel_implication_61 o) (axSchanuelUniformisationOfParts_of_open o)
theorem axSchanuelOnArc_holds (o : Open) : SiegelZilberPink.AxSchanuelOnArc :=
  axSchanuel_of_parts₂ o (goodLevelExists_of_open o) (axSchanuel_lemma_2 o) (axSchanuel_lemma_7 o) (axSchanuel_lemma_60 o) (conn_of_open o) (axSchanuelUniformisation_of_open o)
theorem count_of_open (_o : Open) : SiegelZilberPink.ThetaPointCount :=
  SiegelZilberPink.Count.thetaPointCount_holds
theorem pointCountLevelAfterConstant_of_open (o : Open) : SiegelZilberPink.PointCountLevelAfterConstant :=
  SiegelZilberPink.pointCountLevelAfterConstant_of (count_of_open o)
theorem lieAlgebra_lemma_3 (_o : Open) : SiegelZilberPink.L3 :=
  SiegelZilberPink.L3_holds
theorem lieAlgebra_lemma_4 (_o : Open) : SiegelZilberPink.L4 :=
  SiegelZilberPink.L4_holds
theorem lieAlgebra_lemma_5 (_o : Open) : SiegelZilberPink.L5 :=
  SiegelZilberPink.L5_holds
theorem lieAlgebra_lemma_6 (_o : Open) : SiegelZilberPink.L6 :=
  SiegelZilberPink.L6_holds
theorem lieAlgebra_lemma_7 (_o : Open) : SiegelZilberPink.L7 :=
  SiegelZilberPink.L7_holds
theorem lieAlgebra_lemma_8 (_o : Open) : SiegelZilberPink.L8 :=
  SiegelZilberPink.L8_holds
theorem lieAlgebra_lemma_9 (_o : Open) : SiegelZilberPink.L9 :=
  SiegelZilberPink.L9_holds
theorem lieAlgebra_lemma_10 (_o : Open) : SiegelZilberPink.TightHullExists :=
  SiegelZilberPink.tightHullExists_holds
theorem specialDomainsAdmissible_of_open (_o : Open) : SiegelZilberPink.SpecialDomainsAdmissible :=
  SiegelZilberPink.specialDomainsAdmissible_holds
theorem transportOfStructure_of_open (_o : Open) : SiegelZilberPink.LieTransportOfStructure :=
  SiegelZilberPink.lieTransportOfStructure_holds
theorem size_lemma_1 (_o : Open) : SiegelZilberPink.S1 :=
  SiegelZilberPink.S1_holds
theorem size_lemma_3 (_o : Open) : SiegelZilberPink.S3 :=
  SiegelZilberPink.S3_holds
theorem size_lemma_4 (_o : Open) : SiegelZilberPink.S4 :=
  SiegelZilberPink.S4_holds
theorem size_lemma_5 (_o : Open) : SiegelZilberPink.S5 :=
  SiegelZilberPink.integral_matrices_bounded_weighted_form
theorem size_lemma_8 (_o : Open) : SiegelZilberPink.S8 :=
  SiegelZilberPink.qf_adjoint_on_centraliser
theorem reducedIntegralTensorBound_implication_of_open (_o : Open) : SiegelZilberPink.LemS_of :=
  SiegelZilberPink.integral_projector_size_bound_of
theorem reducedIntegralTensorBound_of_open (o : Open) : SiegelZilberPink.ReducedIntegralTensorBound :=
  reducedIntegralTensorBound_implication_of_open o (complex_structure_properties_of_open o) (lieAlgebra_lemma_3 o) (lieAlgebra_lemma_5 o) (size_lemma_1 o) (size_lemma_3 o) (size_lemma_4 o) (size_lemma_5 o)
theorem galoisMarkingInverse_of_open (o : Open) : SiegelZilberPink.GaloisMarkingInverse :=
  SiegelZilberPink.ThetaGaloisAction.gal3 (complex_structure_properties_of_open o)
theorem fillingOfHolomorphy_of_open (_o : Open) : SiegelZilberPink.FillingOfHolomorphy :=
  SiegelZilberPink.Bridge.fill_of
theorem holomorphicContDiff_of_open (_o : Open) : SiegelZilberPink.HolomorphicCauchyEstimates :=
  SiegelZilberPink.holomorphicContDiff_holds
theorem fill_of_open (o : Open) : SiegelZilberPink.ImmersedSubsetFillsVariety :=
  fillingOfHolomorphy_of_open o (holomorphicContDiff_of_open o)
theorem axSchanuel_thetaModerateGrowth (o : Open) : SiegelZilberPink.AxSchanuelOnArc.M0c :=
  ((SiegelZilberPink.AxSchanuelOnArc.conn_and_M2_and_M0c_of_parts (galoisMarkingComposition_of_open o) (goodLevelExists_of_open o) (theta_properties_at_good_level o) (siegelSpace_lemma_7 o) (properOffBoundary_of_open o) (axSchanuel_lemma_11 o) (axSchanuel_lemma_1 o) (axSchanuel_lemma_2 o) (axSchanuel_symplecticAction o) (axSchanuel_lemma_3 o) (axSchanuel_lemma_4 o) (axSchanuel_lemma_5 o) (axSchanuel_siegelEvaluationKernel o) (axSchanuel_lemma_45 o) (axSchanuel_lemma_13 o) (thetaSeriesAnalyticImplication_holds₂ o) (thetaModerateGrowthImplication_holds₂ o) (axSchanuel_lemma_14 o) (moderateGrowthAlgebraImplication_holds₂ o) (complexStructureBoundsImplication_holds₂ o) (axSchanuel_lemma_15 o) (thetaTransformationLawImplication_holds₂ o) (firstMomentsSpanImplication_holds₂ o) (firstMomentMatrixImplication_holds₂ o) (thetaConstantWeightImplication_holds₂ o) (axSchanuel_implication_17 o) (axSchanuel_implication_16 o) (fullSymplecticOfParts_of_open o) (axSchanuel_implication_18 o) (axSchanuel_implication_19 o) (axSchanuel_implication_23 o) (axSchanuel_implication_20 o) (axSchanuel_implication_21 o) (axSchanuel_implication_22 o) (connOfParts_of_open o)).2).2
theorem axSchanuel_lemma_16 (o : Open) : SiegelZilberPink.AxSchanuelOnArc.M2 :=
  ((SiegelZilberPink.AxSchanuelOnArc.conn_and_M2_and_M0c_of_parts (galoisMarkingComposition_of_open o) (goodLevelExists_of_open o) (theta_properties_at_good_level o) (siegelSpace_lemma_7 o) (properOffBoundary_of_open o) (axSchanuel_lemma_11 o) (axSchanuel_lemma_1 o) (axSchanuel_lemma_2 o) (axSchanuel_symplecticAction o) (axSchanuel_lemma_3 o) (axSchanuel_lemma_4 o) (axSchanuel_lemma_5 o) (axSchanuel_siegelEvaluationKernel o) (axSchanuel_lemma_45 o) (axSchanuel_lemma_13 o) (thetaSeriesAnalyticImplication_holds₂ o) (thetaModerateGrowthImplication_holds₂ o) (axSchanuel_lemma_14 o) (moderateGrowthAlgebraImplication_holds₂ o) (complexStructureBoundsImplication_holds₂ o) (axSchanuel_lemma_15 o) (thetaTransformationLawImplication_holds₂ o) (firstMomentsSpanImplication_holds₂ o) (firstMomentMatrixImplication_holds₂ o) (thetaConstantWeightImplication_holds₂ o) (axSchanuel_implication_17 o) (axSchanuel_implication_16 o) (fullSymplecticOfParts_of_open o) (axSchanuel_implication_18 o) (axSchanuel_implication_19 o) (axSchanuel_implication_23 o) (axSchanuel_implication_20 o) (axSchanuel_implication_21 o) (axSchanuel_implication_22 o) (connOfParts_of_open o)).2).1
theorem tightIdealNormalisedOfParts_of_open (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.TightIdealNormalisedOfParts :=
  SiegelZilberPink.AxSchanuelOnArc.tightIdealNormalisedOfParts_holds
theorem axSchanuel_complexStructureDerivative (o : Open) : SiegelZilberPink.AxSchanuelOnArc.J4 :=
  complexStructureDerivativeImplication_holds₂ o (axSchanuel_lemma_11 o) (axSchanuel_lemma_1 o) (axSchanuel_lemma_3 o)
theorem axSchanuel_lemma_43 (o : Open) : SiegelZilberPink.AxSchanuelOnArc.C2c :=
  axSchanuel_implication_43 o (axSchanuel_symplecticAction o)
theorem axSchanuel_complexStructureConstancy (o : Open) : SiegelZilberPink.AxSchanuelOnArc.K4f :=
  complexStructureConstancyImplication_holds₂ o (axSchanuel_lemma_3 o) (axSchanuel_lemma_43 o)
theorem axSchanuel_lemma_10 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.A5 :=
  SiegelZilberPink.AxSchanuelOnArc.anticommuting_part_ideal
theorem tightIdealNormalised_of_open (o : Open) : SiegelZilberPink.AxSchanuelOnArc.TightIdealNormalised :=
  tightIdealNormalisedOfParts_of_open o (axSchanuel_lemma_1 o) (axSchanuel_lemma_3 o) (axSchanuel_complexStructureDerivative o) (axSchanuel_complexStructureConstancy o) (axSchanuel_lemma_7 o) (axSchanuel_lemma_9 o) (axSchanuel_lemma_10 o)
theorem axSchanuel_lemma_37 (o : Open) : SiegelZilberPink.AxSchanuelOnArc.C1a :=
  axSchanuel_implication_37 o (axSchanuel_lemma_35 o) (axSchanuel_lemma_36 o)
theorem axSchanuel_lemma_39 (o : Open) : SiegelZilberPink.AxSchanuelOnArc.C1c :=
  axSchanuel_implication_39 o (axSchanuel_lemma_37 o) (axSchanuel_lemma_38 o)
theorem axSchanuel_lemma_40 (o : Open) : SiegelZilberPink.AxSchanuelOnArc.C1 :=
  axSchanuel_implication_40 o (axSchanuel_symplecticAction o) (axSchanuel_lemma_37 o) (axSchanuel_lemma_39 o)
theorem axSchanuel_lemma_41 (o : Open) : SiegelZilberPink.AxSchanuelOnArc.C2a :=
  axSchanuel_implication_41 o (axSchanuel_symplecticAction o)
theorem axSchanuel_implication_69 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.C2f_of :=
  SiegelZilberPink.AxSchanuelOnArc.vanishing_product_covering_implication
theorem axSchanuel_lemma_62 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.F1 :=
  SiegelZilberPink.AxSchanuelOnArc.F1_holds
theorem axSchanuel_lemma_63 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.F2 :=
  SiegelZilberPink.AxSchanuelOnArc.R.F2_holds
theorem axSchanuel_implication_64 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.F3_of :=
  SiegelZilberPink.AxSchanuelOnArc.section_in_closed_set_implication
theorem axSchanuel_implication_65 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.F4_of :=
  SiegelZilberPink.AxSchanuelOnArc.F4_of_holds
theorem uniformisedSheetComponentOfParts_of_open (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.FixedPartUniformisationOfParts :=
  SiegelZilberPink.AxSchanuelOnArc.fixedPartUniformisationOfParts_holds
theorem axSchanuel_lemma_66 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.F5 :=
  SiegelZilberPink.AxSchanuelOnArc.thetaForms_polynomial_thetaCoordinates
theorem thetaImagePrimeIdealImplication_holds₂ (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.ThetaImagePrimeIdealImplication :=
  SiegelZilberPink.AxSchanuelOnArc.thetaImagePrimeIdealImplication_holds
theorem axSchanuel_implication_67 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.FP_of :=
  SiegelZilberPink.AxSchanuelOnArc.FP_of_holds
theorem siegelSpace_lemma_10 (o : Open) : SiegelZilberPink.FixedPartForBranch :=
  SiegelZilberPink.AxSchanuelOnArc.fp_of_parts (goodLevelExists_of_open o) (fill_of_open o) (axSchanuel_lemma_2 o) (axSchanuel_symplecticAction o) (axSchanuel_thetaModerateGrowth o) (axSchanuel_lemma_16 o) (mon_of_open o) (tightIdealNormalised_of_open o) (axSchanuel_lemma_47 o) (axSchanuel_lemma_48 o) (axSchanuel_lemma_40 o) (axSchanuel_lemma_39 o) (axSchanuel_lemma_70 o) (axSchanuel_lemma_41 o) (axSchanuel_lemma_43 o) (axSchanuel_implication_69 o) (axSchanuel_lemma_62 o) (axSchanuel_lemma_63 o) (axSchanuel_implication_64 o) (axSchanuel_implication_65 o) (uniformisedSheetComponentOfParts_of_open o) (axSchanuel_lemma_66 o) (thetaImagePrimeIdealImplication_holds₂ o) (axSchanuel_implication_67 o)
theorem lieAlgebra_lemma_15 (_o : Open) : SiegelZilberPink.CMPointsDense :=
  SiegelZilberPink.cmPointsDense_holds
theorem lieAlgebra_lemma_16 (_o : Open) : SiegelZilberPink.CMPointsCountable :=
  SiegelZilberPink.cmPointsCountable_holds
theorem galoisMarkingSymplecticCompat_of_open (o : Open) : SiegelZilberPink.GaloisMarkingSymplecticCompat :=
  SiegelZilberPink.ThetaGaloisAction.galoisMarkingSymplecticCompat_holds_of_lemmas (complex_structure_properties_of_open o) (rational_symplectic_action_properties_of_open o)
theorem algebraicity_lemma_0 (o : Open) : SiegelZilberPink.C0 :=
  SiegelZilberPink.P1.oC0 (rational_symplectic_action_properties_of_open o) (galoisMarkingSymplecticCompat_of_open o) (galoisMarkingInverse_of_open o)
theorem algebraicity_aux_lemma_3 (_o : Open) : SiegelZilberPink.C3a :=
  SiegelZilberPink.P1.conjugationAuxiliary_holds
theorem algebraicity_lemma_3 (o : Open) : SiegelZilberPink.C3 :=
  SiegelZilberPink.P1.oC3 (lieAlgebra_lemma_3 o) (algebraicity_aux_lemma_3 o)
theorem translatesLocallyFinite_of_open (_o : Open) : SiegelZilberPink.TranslatesLocallyFinite :=
  SiegelZilberPink.translatesLocallyFinite_holds
theorem siegelSpace_lemma_3 (_o : Open) : SiegelZilberPink.A3 :=
  SiegelZilberPink.exists_holomorphicChart_weaklySpecial
theorem siegelSpace_lemma_4 (_o : Open) : SiegelZilberPink.A4 :=
  SiegelZilberPink.identity_theorem_convex_open
theorem siegelSpace_lemma_8 (_o : Open) : SiegelZilberPink.A8 :=
  SiegelZilberPink.coneMap_isImmersion
theorem siegelSpace_lemma_9 (_o : Open) : SiegelZilberPink.A9 :=
  SiegelZilberPink.zariskiDense_image_of_injective_derivative
theorem cone_of_open (o : Open) : SiegelZilberPink.ConeFillsClosure :=
  SiegelZilberPink.FillCriterion.cone_of_fill (fill_of_open o)
theorem mod_of_open (o : Open) : SiegelZilberPink.MOD :=
  SiegelZilberPink.WeaklySpecialDomains.thetaConstantsGiveModel_of_nonvanishing (theta_properties_at_good_level o)
theorem homomorphismExtension_of_open (_o : Open) : SiegelZilberPink.F.HomExtensionNonvanishing :=
  SiegelZilberPink.F.homomorphismExtension_holds
theorem commutativeAlgebra_lemma_1 (o : Open) : SiegelZilberPink.F.K1 :=
  SiegelZilberPink.F.K1_of (homomorphismExtension_of_open o)
theorem commutativeAlgebra_lemma_2 (_o : Open) : SiegelZilberPink.F.K2 :=
  SiegelZilberPink.F.K2_holds
theorem commutativeAlgebra_lemma_4 (o : Open) : SiegelZilberPink.F.KrullDimensionRank :=
  SiegelZilberPink.F.dimensionRank_of_K1_of_K2 (commutativeAlgebra_lemma_1 o) (commutativeAlgebra_lemma_2 o)
theorem weaklySpecialAlgebraicity_of_open (o : Open) : SiegelZilberPink.WeaklySpecialAlgebraicity :=
  SiegelZilberPink.WeaklySpecialDomains.weaklySpecialAlgebraicity_of (rational_symplectic_action_properties_of_open o) (lieAlgebra_lemma_9 o) (theta_properties_at_good_level o) (siegelSpace_lemma_3 o) (siegelSpace_lemma_4 o) (siegelSpace_lemma_7 o) (siegelSpace_lemma_8 o) (siegelSpace_lemma_9 o) (cone_of_open o) (mod_of_open o) (commutativeAlgebra_lemma_1 o) (commutativeAlgebra_lemma_2 o) (commutativeAlgebra_lemma_4 o)
theorem siegelSpace_lemma_11 (o : Open) : SiegelZilberPink.ThetaCharacteristicShift :=
  SiegelZilberPink.P1.thetaCharacteristicShift_of_action (rational_symplectic_action_properties_of_open o)
theorem galoisMarkingTransfer_of_open (o : Open) : SiegelZilberPink.GaloisMarkingTransfer :=
  SiegelZilberPink.ThetaGaloisAction.galoisMarkingTransfer_of_markingExists (complex_structure_properties_of_open o) (rational_symplectic_action_properties_of_open o) (galoisMarkingExists_of_open o)
theorem algebraicity_lemma_1 (o : Open) : SiegelZilberPink.C1 :=
  SiegelZilberPink.P1.oC1 (siegelSpace_lemma_11 o) (galoisMarkingTransfer_of_open o) (algebraicity_lemma_0 o)
theorem zeroSetTransport_holds (_o : Open) : SiegelZilberPink.F.ZeroSetTransport :=
  SiegelZilberPink.F.closed_transport_along_correspondence
theorem algebraicity_lemma_4 (o : Open) : SiegelZilberPink.C4 :=
  SiegelZilberPink.P1.c4 (rational_symplectic_action_properties_of_open o) (transportOfStructure_of_open o) (translatesLocallyFinite_of_open o) (theta_properties_at_good_level o) (galoisMarkingComposition_of_open o) (siegelSpace_lemma_11 o) (weaklySpecialAlgebraicity_of_open o) (algebraicity_lemma_1 o) (zeroSetTransport_holds o)
theorem pointsOffTranslates_of_open (_o : Open) : SiegelZilberPink.SingleTranslateOpenDense :=
  SiegelZilberPink.pointsOffTranslates_holds
theorem algebraicity_aux_lemma_2 (_o : Open) : SiegelZilberPink.C2a :=
  SiegelZilberPink.WeaklySpecialDomains.fixed_vectors_of_congruent_one_mod_four
theorem algebraicity_lemma_2 (o : Open) : SiegelZilberPink.C2 :=
  SiegelZilberPink.WeaklySpecialDomains.C2_of (complex_structure_properties_of_open o) (rational_symplectic_action_properties_of_open o) (lieAlgebra_lemma_3 o) (lieAlgebra_lemma_9 o) (lieAlgebra_lemma_10 o) (transportOfStructure_of_open o) (size_lemma_8 o) (algebraicity_aux_lemma_2 o)
theorem algebraicity_lemma_5 (o : Open) : SiegelZilberPink.C5 :=
  SiegelZilberPink.P1.c5 (lieAlgebra_lemma_5 o) (lieAlgebra_lemma_10 o) (algebraicity_lemma_0 o) (algebraicity_lemma_2 o) (algebraicity_aux_lemma_3 o) (algebraicity_lemma_3 o)
theorem algebraicity_lemma_6 (o : Open) : SiegelZilberPink.C6 :=
  SiegelZilberPink.P1.c6 (rational_symplectic_action_properties_of_open o) (lieAlgebra_lemma_9 o) (lieAlgebra_lemma_10 o) (pointsOffTranslates_of_open o) (theta_properties_at_good_level o) (galoisMarkingComposition_of_open o) (weaklySpecialAlgebraicity_of_open o) (algebraicity_lemma_1 o) (algebraicity_lemma_4 o) (algebraicity_lemma_5 o) (zeroSetTransport_holds o)
theorem algebraicity_lemma_7 (o : Open) : SiegelZilberPink.C7 :=
  SiegelZilberPink.P1.c7 (rational_symplectic_action_properties_of_open o) (lieAlgebra_lemma_9 o) (lieAlgebra_lemma_10 o) (transportOfStructure_of_open o) (translatesLocallyFinite_of_open o) (weaklySpecialAlgebraicity_of_open o) (algebraicity_lemma_0 o) (algebraicity_lemma_1 o) (algebraicity_lemma_3 o) (algebraicity_lemma_4 o) (algebraicity_lemma_6 o) (zeroSetTransport_holds o)
theorem algebraicity_lemma_8 (o : Open) : SiegelZilberPink.C8 :=
  SiegelZilberPink.P1.c8 (rational_symplectic_action_properties_of_open o) (lieAlgebra_lemma_9 o) (lieAlgebra_lemma_10 o) (transportOfStructure_of_open o) (translatesLocallyFinite_of_open o) (algebraicity_lemma_0 o) (algebraicity_lemma_2 o) (algebraicity_lemma_3 o) (algebraicity_lemma_6 o)
theorem algebraicity_lemma_9 (o : Open) : SiegelZilberPink.C9 :=
  SiegelZilberPink.P1.oC9 (lieAlgebra_lemma_3 o) (lieAlgebra_lemma_4 o) (galoisMarkingInverse_of_open o) (algebraicity_lemma_0 o) (algebraicity_aux_lemma_3 o)
theorem conj_of_open (o : Open) : SiegelZilberPink.WeaklySpecialConjugate :=
  SiegelZilberPink.P1.weaklySpecialConjugate_of_parts (goodLevelExists_of_open o) (siegelSpace_lemma_10 o) (lieAlgebra_lemma_4 o) (lieAlgebra_lemma_9 o) (lieAlgebra_lemma_10 o) (specialDomainsAdmissible_of_open o) (lieAlgebra_lemma_15 o) (lieAlgebra_lemma_16 o) (algebraicity_lemma_0 o) (algebraicity_lemma_3 o) (algebraicity_lemma_7 o) (algebraicity_lemma_8 o) (algebraicity_lemma_9 o)
theorem frame_of_open (o : Open) : SiegelZilberPink.MumfordTateComplexityBound.Frame :=
  ⟨(complex_structure_properties_of_open o), (rational_symplectic_action_properties_of_open o), (lieAlgebra_lemma_3 o), (lieAlgebra_lemma_4 o), (lieAlgebra_lemma_5 o), (lieAlgebra_lemma_6 o), (lieAlgebra_lemma_7 o), (lieAlgebra_lemma_8 o), (lieAlgebra_lemma_9 o), (lieAlgebra_lemma_10 o), (specialDomainsAdmissible_of_open o), (transportOfStructure_of_open o), (size_lemma_1 o), (size_lemma_3 o), (size_lemma_4 o), (size_lemma_5 o), (size_lemma_8 o), (reducedIntegralTensorBound_of_open o), (base_of_open o), (red_of_open o), (galoisMarkingExists_of_open o), (galoisMarkingInverse_of_open o), (galoisMarkingComposition_of_open o), (conj_of_open o)⟩
theorem heightBound_of_parts (_o : Open) : SiegelZilberPink.SiegelHeightBound.HT_of :=
  SiegelZilberPink.SiegelHeightBound.ht_of
theorem existsLevelQuarterTransversals_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.ExistsLevelQuarterTransversals :=
  SiegelZilberPink.Bridge.quarter_transversal_level (siegelSpace_lemma_1 o)
theorem est_of_open (o : Open) : SiegelZilberPink.MumfordTateComplexityBound.EST :=
  (SiegelZilberPink.MumfordTateComplexityBound.part3 (frame_of_open o)).1
theorem heightBound_lemma_1 (_o : Open) : SiegelZilberPink.SiegelHeightBound.ThetaHeightInequality :=
  SiegelZilberPink.Bridge.sz_holds
theorem dsc_of_open (_o : Open) : SiegelZilberPink.SiegelHeightBound.DiscriminantRamifiedPrimesBound :=
  SiegelZilberPink.ThetaNullArithmetic.dsc
theorem complexAutExtension_of_open (_o : Open) : SiegelZilberPink.F.ComplexAutomorphismExtension₂ :=
  SiegelZilberPink.F.complexAutExtension_holds
theorem ram_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.RamifiedPrimeInertia :=
  SiegelZilberPink.ThetaNullArithmetic.ram (complexAutExtension_of_open o)
theorem radicalBoundOfParts_of_open (_o : Open) : SiegelZilberPink.SiegelHeightBound.RadicalBoundOfParts :=
  SiegelZilberPink.SiegelHeightBound.OneClassEstimate.rad_of
theorem classesOfParts_of_open (_o : Open) : SiegelZilberPink.SiegelHeightBound.ClassesOfParts :=
  SiegelZilberPink.SiegelHeightBound.OneClassEstimate.cls_of
theorem auxiliaryFunction_lemma_1 (_o : Open) : SiegelZilberPink.ScaleAuxiliaryFunction.ScaleBaseChange :=
  SiegelZilberPink.ScaleAuxiliaryFunction.AuxiliaryFunctionMain.sc2
theorem auxiliaryFunction_lemma_2 (_o : Open) : SiegelZilberPink.ScaleAuxiliaryFunction.AuxiliaryFunctionExists :=
  SiegelZilberPink.ScaleAuxiliaryFunction.AuxiliaryFunctionMain.ax
theorem minpolyConstantTermBound_of_open (_o : Open) : SiegelZilberPink.ScaleAuxiliaryFunction.MinpolyConstantTermBound :=
  SiegelZilberPink.ScaleAuxiliaryFunction.AuxiliaryFunctionMain.star
theorem auxiliaryFunction_lemma_3 (_o : Open) : SiegelZilberPink.ScaleAuxiliaryFunction.P1 :=
  SiegelZilberPink.ScaleAuxiliaryFunction.AuxiliaryCoeffBounds.p1
theorem rel_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.SmallHouseOfScaledValue :=
  SiegelZilberPink.SiegelHeightBound.I.rel (auxiliaryFunction_lemma_3 o) (minpolyConstantTermBound_of_open o)
theorem thetaRelationHeightBound_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.ThetaRelationHeightBound :=
  SiegelZilberPink.SiegelHeightBound.I.thetaRelationHeightBound_of_relations (rel_of_open o)
theorem heightBound_implication_2 (_o : Open) : SiegelZilberPink.SiegelHeightBound.LevelFieldPlacesOfParts :=
  SiegelZilberPink.SiegelHeightBound.levelFieldPlacesOfParts_holds
theorem perfectIdealDenominator_of_open (o : Open) : SiegelZilberPink.IdealDenominatorBound :=
  SiegelZilberPink.perfectIdealDenominator_holds (complex_structure_properties_of_open o) (lieAlgebra_lemma_3 o) (lieAlgebra_lemma_5 o)
theorem axSchanuel_adjointHodgeRep (o : Open) : SiegelZilberPink.AxSchanuelOnArc.HAd :=
  adjointHodgeRepImplication_holds₂ o (axSchanuel_lemma_11 o) (axSchanuel_lemma_1 o) (axSchanuel_lemma_2 o) (axSchanuel_lemma_3 o) (axSchanuel_complexStructureDerivative o)
theorem axSchanuel_lemma_42 (o : Open) : SiegelZilberPink.AxSchanuelOnArc.C2b :=
  axSchanuel_implication_42 o (axSchanuel_lemma_70 o)
theorem axSchanuel_lemma_44 (o : Open) : SiegelZilberPink.AxSchanuelOnArc.C2d :=
  axSchanuel_implication_44 o (axSchanuel_symplecticAction o)
theorem axSchanuel_lemma_68 (o : Open) : SiegelZilberPink.AxSchanuelOnArc.C2e :=
  axSchanuel_implication_68 o (axSchanuel_symplecticAction o) (axSchanuel_lemma_44 o)
theorem axSchanuel_lemma_12 (_o : Open) : SiegelZilberPink.AxSchanuelOnArc.U2 :=
  SiegelZilberPink.AxSchanuelOnArc.U2_holds
theorem axSchanuel_lemma_25 (o : Open) : SiegelZilberPink.AxSchanuelOnArc.K1 :=
  axSchanuel_implication_25 o (axSchanuel_lemma_11 o) (axSchanuel_lemma_12 o) (axSchanuel_lemma_24 o)
theorem axSchanuel_lemma_31 (o : Open) : SiegelZilberPink.AxSchanuelOnArc.SiegelLogDetVariation :=
  axSchanuel_implication_31 o (axSchanuel_lemma_11 o) (axSchanuel_lemma_3 o) (axSchanuel_lemma_25 o)
theorem axSchanuel_lemma_27 (o : Open) : SiegelZilberPink.AxSchanuelOnArc.K2 :=
  axSchanuel_implication_27 o (axSchanuel_lemma_26 o)
theorem axSchanuel_lemma_29 (o : Open) : SiegelZilberPink.AxSchanuelOnArc.K3 :=
  axSchanuel_implication_29 o (axSchanuel_lemma_28 o)
theorem axSchanuel_logarithmicGrowth (o : Open) : SiegelZilberPink.AxSchanuelOnArc.K4c :=
  logarithmicGrowthImplication_holds₂ o (axSchanuel_symplecticAction o) (axSchanuel_lemma_68 o) (axSchanuel_lemma_29 o)
theorem axSchanuel_fibreMaximumConstant (o : Open) : SiegelZilberPink.AxSchanuelOnArc.K4d :=
  fibreMaximumConstantImplication_holds₂ o (axSchanuel_lemma_42 o) (axSchanuel_lemma_27 o) (axSchanuel_logarithmicGrowth o)
theorem axSchanuel_lemma_33 (o : Open) : SiegelZilberPink.AxSchanuelOnArc.K4 :=
  axSchanuel_implication_33 o (axSchanuel_lemma_3 o) (axSchanuel_lemma_30 o) (axSchanuel_lemma_31 o) (axSchanuel_fibreMaximumConstant o) (axSchanuel_lemma_32 o) (axSchanuel_complexStructureConstancy o)
theorem geometricBound_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.SmallIdealOrFewTranslates :=
  SiegelZilberPink.SiegelHeightBound.geo_open (complex_structure_properties_of_open o) (rational_symplectic_action_properties_of_open o) (lieAlgebra_lemma_3 o) (lieAlgebra_lemma_4 o) (lieAlgebra_lemma_5 o) (lieAlgebra_lemma_9 o) (lieAlgebra_lemma_10 o) (specialDomainsAdmissible_of_open o) (transportOfStructure_of_open o) (perfectIdealDenominator_of_open o) (axSchanuel_lemma_11 o) (axSchanuel_lemma_1 o) (axSchanuel_lemma_2 o) (axSchanuel_lemma_3 o) (axSchanuel_adjointHodgeRep o) (axSchanuel_lemma_70 o) (axSchanuel_lemma_42 o) (axSchanuel_lemma_44 o) (axSchanuel_lemma_68 o) (axSchanuel_lemma_33 o) (mon_of_open o) (axSchanuel_lemma_6 o)
theorem ext_of_open (_o : Open) : SiegelZilberPink.ScaleAuxiliaryFunction.IntegralHomExtension₂ :=
  SiegelZilberPink.ScaleAuxiliaryFunction.ScalePreliminaries.ext
theorem heightBound_lemma_3 (_o : Open) : SiegelZilberPink.SiegelHeightBound.DoublingMatrixAlgebra :=
  SiegelZilberPink.SiegelGenusDoubling.DB1_holds
theorem doublingSiegelSpaceOfParts_holds (_o : Open) : SiegelZilberPink.SiegelHeightBound.DoublingSiegelSpaceOfParts :=
  SiegelZilberPink.SiegelGenusDoubling.DB2_of_holds
theorem heightBound_doublingSiegelSpace (o : Open) : SiegelZilberPink.SiegelHeightBound.DoublingSiegelSpace :=
  doublingSiegelSpaceOfParts_holds o (complex_structure_properties_of_open o) (axSchanuel_lemma_2 o) (axSchanuel_lemma_3 o) (heightBound_lemma_3 o)
theorem doublingPairOfParts_of_open (_o : Open) : SiegelZilberPink.SiegelHeightBound.DoublingPairOfParts :=
  SiegelZilberPink.SiegelGenusDoubling.doublingPairOfParts_holds
theorem doublingPair_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.SectionPairSeparation :=
  doublingPairOfParts_of_open o (axSchanuel_lemma_2 o) (heightBound_lemma_3 o) (heightBound_doublingSiegelSpace o)
theorem complexAutOfAlgIndependent_of_open (o : Open) : SiegelZilberPink.F.ComplexAutOfAlgIndependent :=
  SiegelZilberPink.F.complexAutOfAlgIndependent_of (complexAutExtension_of_open o)
theorem heightBound_lemma_4 (o : Open) : SiegelZilberPink.SiegelHeightBound.ArtinDescentOfEquations :=
  SiegelZilberPink.SiegelGenusDoubling.dq_of_complexAutOfAlgIndependent (complexAutOfAlgIndependent_of_open o)
theorem modularForm_lemma_0 (o : Open) : SiegelZilberPink.T0 :=
  SiegelZilberPink.WeaklySpecialDomains.T0_of (lieAlgebra_lemma_16 o) (siegelSpace_lemma_11 o) (algebraicity_lemma_9 o) (complexAutOfAlgIndependent_of_open o)
theorem thetaRelationsFinitelyGenerated_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.ThetaRelationsFinitelyGenerated :=
  SiegelZilberPink.SiegelGenusDoubling.ThetaEquationsOfInputs (heightBound_lemma_4 o) (modularForm_lemma_0 o)
theorem auxiliaryFunction_lemma_4 (_o : Open) : SiegelZilberPink.ScaleAuxiliaryFunction.P3 :=
  SiegelZilberPink.ScaleAuxiliaryFunction.AuxiliaryCoeffBounds.p3
theorem auxiliaryFunction_lemma_5 (_o : Open) : SiegelZilberPink.ScaleAuxiliaryFunction.H3 :=
  SiegelZilberPink.ScaleAuxiliaryFunction.AuxiliaryFunctionMain.h3
theorem disc_of_open (_o : Open) : SiegelZilberPink.ScaleAuxiliaryFunction.DiscriminantAsResultant :=
  SiegelZilberPink.ScaleAuxiliaryFunction.AuxiliaryFunctionMain.disc
theorem minimalPolynomialEquations_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.MinimalPolynomialEquations :=
  SiegelZilberPink.SiegelHeightBound.HeightFractionEquations.eqs (auxiliaryFunction_lemma_4 o) (auxiliaryFunction_lemma_5 o) (disc_of_open o)
theorem auxiliaryFunction_lemma_6 (_o : Open) : SiegelZilberPink.ScaleAuxiliaryFunction.H0 :=
  SiegelZilberPink.ScaleAuxiliaryFunction.ScalePreliminaries.h0
theorem opn_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.ModelPointsNearby :=
  SiegelZilberPink.SiegelHeightBound.HeightFractionEquations.opn (auxiliaryFunction_lemma_6 o)
theorem cov_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.CoveringSheetThroughPoint :=
  SiegelZilberPink.SiegelHeightBound.I.cov (rational_symplectic_action_properties_of_open o) (theta_properties_at_good_level o) (axSchanuel_lemma_2 o) (axSchanuel_symplecticAction o) (axSchanuel_lemma_35 o) (axSchanuel_lemma_37 o) (axSchanuel_lemma_41 o) (axSchanuel_lemma_16 o) (auxiliaryFunction_lemma_3 o) (ext_of_open o) (heightBound_lemma_3 o) (heightBound_doublingSiegelSpace o) (doublingPair_of_open o) (thetaRelationsFinitelyGenerated_of_open o) (rel_of_open o) (minimalPolynomialEquations_of_open o) (opn_of_open o)
theorem mumfordTateComplexity_lemma_4 (o : Open) : SiegelZilberPink.MumfordTateComplexityBound.G4 :=
  SiegelZilberPink.MumfordTateComplexityBound.g4 (rational_symplectic_action_properties_of_open o) (transportOfStructure_of_open o)
theorem x_AG3_C1 (_o : Open) : MumfordTateComplexity.C1 :=
  MumfordTateComplexity.C1_holds
theorem x_AG3_F2 (o : Open) : MumfordTateComplexity.F2 :=
  MumfordTateComplexity.f2 (x_AG3_C1 o)
theorem mumfordTateComplexity_lemma_5 (o : Open) : SiegelZilberPink.MumfordTateComplexityBound.G5 :=
  SiegelZilberPink.MumfordTateComplexityBound.g5 (size_lemma_4 o) (x_AG3_F2 o)
theorem ari_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.ArithmeticSizeEstimate :=
  SiegelZilberPink.SiegelHeightBound.R.ari (rational_symplectic_action_properties_of_open o) (auxiliaryFunction_lemma_3 o) (auxiliaryFunction_lemma_5 o) (mumfordTateComplexity_lemma_4 o) (mumfordTateComplexity_lemma_5 o)
theorem sys_of_open (_o : Open) : SiegelZilberPink.SiegelHeightBound.SiegelNullsSystem :=
  SiegelZilberPink.SiegelGenusDoubling.quarticRelationSystem_holds
theorem thetaSystemHouseBound_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.ThetaSystemHouseBound :=
  SiegelZilberPink.SiegelHeightBound.R.hsu (sys_of_open o)
theorem tha_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.ThetaRationalCharAnalytic :=
  SiegelZilberPink.SiegelGenusDoubling.tha_of_M0c (axSchanuel_thetaModerateGrowth o)
theorem spc_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.GenericSystemSpecialisation :=
  SiegelZilberPink.SiegelHeightBound.IntegralClosureSpecialisation.genericSystemSpecialisation_of_parts (axSchanuel_lemma_43 o) (axSchanuel_lemma_3 o) (tha_of_open o) (sys_of_open o) (ext_of_open o)
theorem abstractSpace_lemma_1 (_o : Open) : SiegelZilberPink.F.P1 :=
  SiegelZilberPink.F.P1_holds
theorem act_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.StabiliserThetaAction :=
  SiegelZilberPink.MarkingGaloisAction.act_of (theta_properties_at_good_level o) (galoisMarkingComposition_of_open o) (siegelSpace_lemma_11 o)
theorem stb_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.RelationIdealOfValues :=
  SiegelZilberPink.SiegelHeightBound.IntegralClosureSpecialisation.conjugates_under_covering_of_parts (fill_of_open o) (abstractSpace_lemma_1 o) (axSchanuel_lemma_3 o) (tha_of_open o) (act_of_open o) (rational_symplectic_action_properties_of_open o)
theorem decompositionGroupFraction_of_open (_o : Open) : SiegelZilberPink.SiegelHeightBound.DecompositionGroupFraction :=
  SiegelZilberPink.SiegelHeightBound.HeightFractionEquations.frac
theorem heightBound_lemma_5 (_o : Open) : SiegelZilberPink.SiegelHeightBound.PeriodicAlgebraicAsymptotic :=
  SiegelZilberPink.SiegelHeightBound.I.pu1
theorem heightBound_lemma_6 (_o : Open) : SiegelZilberPink.SiegelHeightBound.PU2 :=
  SiegelZilberPink.SiegelHeightBound.I.pu2
theorem smk_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.MarkingOfThetaConjugate :=
  SiegelZilberPink.SiegelGenusDoubling.smk_of_markingComposition (rational_symplectic_action_properties_of_open o) (galoisMarkingComposition_of_open o)
theorem deg_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.EmbeddingCountDegreeBound :=
  SiegelZilberPink.MarkingGaloisAction.deg_of (smk_of_open o) (complexAutExtension_of_open o) (siegelSpace_lemma_11 o)
theorem autFixesOfCongruent_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.AutFixesOfCongruent :=
  SiegelZilberPink.SiegelGenusDoubling.autFixesOfCongruent_of (smk_of_open o) (sys_of_open o) (thetaSystemHouseBound_of_open o) (complexAutExtension_of_open o)
theorem branchCoordinates_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.BranchCoordinates :=
  SiegelZilberPink.SiegelHeightBound.R.bra (sys_of_open o) (tha_of_open o)
theorem siegelSpace_lemma_13 (o : Open) : SiegelZilberPink.ThetaNullSizeBound :=
  SiegelZilberPink.thetaDecayBound_holds (rational_symplectic_action_properties_of_open o) (size_lemma_4 o) (theta_properties_at_good_level o)
theorem lim_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.LimitsAtCusp :=
  SiegelZilberPink.SiegelHeightBound.R.lim (rational_symplectic_action_properties_of_open o) (sys_of_open o) (tha_of_open o) (siegelSpace_lemma_13 o) (heightBound_lemma_5 o) (branchCoordinates_of_open o)
theorem avg_of_open (_o : Open) : SiegelZilberPink.SiegelHeightBound.AVG :=
  SiegelZilberPink.SiegelHeightBound.avg
theorem finiteOrbitAverage_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.FiniteOrbitAverage :=
  SiegelZilberPink.SiegelHeightBound.I.share (avg_of_open o)
theorem unn_of_open (_o : Open) : SiegelZilberPink.SiegelHeightBound.FiniteOrbitUnionCount :=
  SiegelZilberPink.SiegelHeightBound.I.finiteOrbitUnionCount_holds
theorem plc_of_open (_o : Open) : SiegelZilberPink.SiegelHeightBound.PlaceConditionsTransport :=
  SiegelZilberPink.SiegelHeightBound.I.placeConditionsTransport_holds
theorem freenessAtLevelFourPrime_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.FreenessAtLevelFourPrime :=
  SiegelZilberPink.ThetaNullArithmetic.fre (sys_of_open o)
theorem kum_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.KummerThetaBranchMonodromy :=
  SiegelZilberPink.SiegelHeightBound.R.kummerThetaBranchMonodromy_of_lieLemmas (complex_structure_properties_of_open o) (rational_symplectic_action_properties_of_open o)
theorem placeAtBranch_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.PlaceAtBranch :=
  SiegelZilberPink.SiegelHeightBound.R.brp (rational_symplectic_action_properties_of_open o) (tha_of_open o) (heightBound_lemma_5 o) (branchCoordinates_of_open o) (act_of_open o) (freenessAtLevelFourPrime_of_open o) (kum_of_open o)
theorem heightBound_lemma_2 (o : Open) : SiegelZilberPink.SiegelHeightBound.LevelFieldPlaceProportion :=
  heightBound_implication_2 o (geometricBound_of_open o) (cov_of_open o) (ari_of_open o) (thetaSystemHouseBound_of_open o) (spc_of_open o) (stb_of_open o) (decompositionGroupFraction_of_open o) (heightBound_lemma_5 o) (heightBound_lemma_6 o) (deg_of_open o) (autFixesOfCongruent_of_open o) (branchCoordinates_of_open o) (lim_of_open o) (finiteOrbitAverage_of_open o) (unn_of_open o) (act_of_open o) (plc_of_open o) (placeAtBranch_of_open o) (axSchanuel_lemma_2 o) (axSchanuel_symplecticAction o) (axSchanuel_lemma_42 o)
theorem integralOfMemPlaces_of_open (_o : Open) : SiegelZilberPink.ScaleAuxiliaryFunction.IntegralOfMemPlaces :=
  SiegelZilberPink.ScaleAuxiliaryFunction.integralOfMemPlaces_holds
theorem locp_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.MarkedPlaceCondition :=
  SiegelZilberPink.ThetaNullArithmetic.localIntegrality_of_houseBound (thetaSystemHouseBound_of_open o) (deg_of_open o) (integralOfMemPlaces_of_open o) (sys_of_open o)
theorem div_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.LocalDivisionAtPlace :=
  SiegelZilberPink.ThetaNullArithmetic.div_of (integralOfMemPlaces_of_open o)
theorem val_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.FunctionValuesHouseBound :=
  ((((((SiegelZilberPink.ThetaNullArithmetic.all).2).2).2).2).2).1 (auxiliaryFunction_lemma_5 o) (auxiliaryFunction_lemma_3 o)
theorem normProductFormula_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.NormProductFormula :=
  (((((SiegelZilberPink.ThetaNullArithmetic.all).2).2).2).2).1 (complexAutExtension_of_open o)
theorem prm_of_open (_o : Open) : SiegelZilberPink.SiegelHeightBound.SmallPrimeNotDividing :=
  SiegelZilberPink.SiegelHeightBound.OneClassEstimate.smallPrimeNotDividing_holds
theorem cls_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.OneClassBound :=
  classesOfParts_of_open o (auxiliaryFunction_lemma_1 o) (auxiliaryFunction_lemma_2 o) (minpolyConstantTermBound_of_open o) (thetaRelationHeightBound_of_open o) (heightBound_lemma_2 o) (thetaSystemHouseBound_of_open o) (deg_of_open o) (locp_of_open o) (div_of_open o) (val_of_open o) (normProductFormula_of_open o) (prm_of_open o)
theorem x_AG3_F0 (_o : Open) : MumfordTateComplexity.F0 :=
  MumfordTateComplexity.f0
theorem mumfordTateComplexity_lemma_2 (o : Open) : SiegelZilberPink.MumfordTateComplexityBound.G2 :=
  SiegelZilberPink.MumfordTateComplexityBound.g2 (complex_structure_properties_of_open o) (galoisMarkingInverse_of_open o) (x_AG3_F0 o)
theorem mumfordTateComplexity_lemma_1 (o : Open) : SiegelZilberPink.MumfordTateComplexityBound.D1 :=
  SiegelZilberPink.MumfordTateComplexityBound.d1 (complex_structure_properties_of_open o)
theorem mumfordTateComplexity_aux_lemma_1 (o : Open) : SiegelZilberPink.MumfordTateComplexityBound.D1b :=
  SiegelZilberPink.MumfordTateComplexityBound.d1b (complex_structure_properties_of_open o) (base_of_open o) (mumfordTateComplexity_lemma_1 o)
theorem mumfordTateComplexity_lemma_3 (o : Open) : SiegelZilberPink.MumfordTateComplexityBound.G3 :=
  SiegelZilberPink.MumfordTateComplexityBound.g3 (lieAlgebra_lemma_10 o) (conj_of_open o) (mumfordTateComplexity_aux_lemma_1 o)
theorem mumfordTateComplexity_lemma_7 (o : Open) : SiegelZilberPink.MumfordTateComplexityBound.G7 :=
  SiegelZilberPink.MumfordTateComplexityBound.T.g7 (complex_structure_properties_of_open o) (lieAlgebra_lemma_3 o) (lieAlgebra_lemma_4 o) (lieAlgebra_lemma_5 o) (lieAlgebra_lemma_9 o) (lieAlgebra_lemma_10 o) (specialDomainsAdmissible_of_open o)
theorem car_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.MarkingFixesProjector :=
  SiegelZilberPink.MarkingGaloisAction.galoisTransport_of (complex_structure_properties_of_open o) (lieAlgebra_lemma_4 o) (lieAlgebra_lemma_5 o) (lieAlgebra_lemma_9 o) (specialDomainsAdmissible_of_open o) (algebraicity_lemma_0 o) (mumfordTateComplexity_lemma_2 o) (mumfordTateComplexity_lemma_3 o) (mumfordTateComplexity_lemma_7 o)
theorem heightBound_lemma_7 (o : Open) : SiegelZilberPink.SiegelHeightBound.MarkingConjugateProjector :=
  SiegelZilberPink.MarkingGaloisAction.mk1_of (smk_of_open o) (car_of_open o) (algebraicity_lemma_0 o) (galoisMarkingComposition_of_open o) (sys_of_open o)
theorem heightBound_lemma_8 (o : Open) : SiegelZilberPink.SiegelHeightBound.TameInertiaMarking :=
  SiegelZilberPink.MarkingGaloisAction.mk2_of (smk_of_open o) (car_of_open o) (complexAutExtension_of_open o) (sys_of_open o)
theorem cnj_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.ConjugateValuations :=
  SiegelZilberPink.ThetaNullArithmetic.conjugation₂ (complexAutExtension_of_open o)
theorem big_of_open (_o : Open) : SiegelZilberPink.SiegelHeightBound.HighVanishingPrimesBound :=
  ((((SiegelZilberPink.ThetaNullArithmetic.all).2).2).2).1
theorem x_AG3_F3 (_o : Open) : MumfordTateComplexity.F3 :=
  MumfordTateComplexity.F3_holds
theorem hgt_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.HeightChangeOfField :=
  SiegelZilberPink.SiegelHeightBound.OneClassEstimate.heightChangeOfField_of_fieldBound (x_AG3_F3 o)
theorem rad_of_open (o : Open) : SiegelZilberPink.SiegelHeightBound.FewRamifiedPrimesOrSmallIdeal :=
  radicalBoundOfParts_of_open o (cls_of_open o) (heightBound_lemma_7 o) (heightBound_lemma_8 o) (cnj_of_open o) (big_of_open o) (hgt_of_open o) (modularForm_lemma_0 o) (lieAlgebra_lemma_5 o) (sys_of_open o)
theorem thetaHouseBound_holds (o : Open) : SiegelZilberPink.MumfordTateComplexityBound.ThetaHouseBound :=
  heightBound_of_parts o (existsLevelQuarterTransversals_of_open o) (galoisMarkingExists_of_open o) (est_of_open o) (heightBound_lemma_1 o) (dsc_of_open o) (ram_of_open o) (rad_of_open o) (x_AG3_F3 o) (lieAlgebra_lemma_10 o)
theorem complexity_bound_of_open (o : Open) : SiegelZilberPink.SiegelComplexityBound :=
  ((SiegelZilberPink.MumfordTateComplexityBound.part3 (frame_of_open o)).2).2 (thetaHouseBound_holds o)
theorem modularForm_aux_lemma_0 (o : Open) : SiegelZilberPink.T0s :=
  SiegelZilberPink.WeaklySpecialDomains.theta_stabiliser_special_sets_of (rational_symplectic_action_properties_of_open o) (lieAlgebra_lemma_4 o) (lieAlgebra_lemma_9 o) (specialDomainsAdmissible_of_open o) (transportOfStructure_of_open o) (theta_properties_at_good_level o) (weaklySpecialAlgebraicity_of_open o)
theorem finD_of_open (_o : Open) : SiegelZilberPink.FiniteBoundedDenominatorAlgebras :=
  SiegelZilberPink.finiteAlgebrasWithDenominator_holds
theorem commutativeAlgebra_lemma_3 (_o : Open) : SiegelZilberPink.F.K3 :=
  SiegelZilberPink.F.closed_set_field_of_definition
theorem cmPointsDenseAlgebraic_holds (o : Open) : SiegelZilberPink.CMPointsDenseAlgebraic :=
  SiegelZilberPink.WeaklySpecialDomains.goodLevelSpecialSets_of_parts (complex_structure_properties_of_open o) (rational_symplectic_action_properties_of_open o) (lieAlgebra_lemma_9 o) (specialDomainsAdmissible_of_open o) (transportOfStructure_of_open o) (lieAlgebra_lemma_15 o) (finD_of_open o) (theta_properties_at_good_level o) (weaklySpecialAlgebraicity_of_open o) (commutativeAlgebra_lemma_3 o) (conj_of_open o) (modularForm_lemma_0 o) (modularForm_aux_lemma_0 o)
theorem lieAlgebra_lemma_13 (_o : Open) : SiegelZilberPink.FiltrationPreservingCriterion :=
  SiegelZilberPink.filtrationPreservingCriterion_holds
theorem abstractSpace_lemma_7 (_o : Open) : SiegelZilberPink.F.N1 :=
  SiegelZilberPink.F.N1_holds
theorem jacobianCriterionAlgebraic_of_open (_o : Open) : SiegelZilberPink.JacobianCriterionAlgebraic :=
  SiegelZilberPink.WeaklySpecialDomains.jacobianCriterionAlgebraic_holds
theorem modularForm_aux_lemma_2 (_o : Open) : SiegelZilberPink.HolomorphicDiscRank :=
  SiegelZilberPink.WeaklySpecialDomains.holomorphicDiscRank_holds
theorem modularForm_aux_lemma_1 (o : Open) : SiegelZilberPink.T1a :=
  SiegelZilberPink.WeaklySpecialDomains.rank_bound_of_jacobianCriterion (jacobianCriterionAlgebraic_of_open o) (modularForm_aux_lemma_2 o)
theorem modularForm_aux_lemma_3 (o : Open) : SiegelZilberPink.T1c :=
  SiegelZilberPink.WeaklySpecialDomains.siegel_point_linear_algebra_of (complex_structure_properties_of_open o) (lieAlgebra_lemma_3 o) (lieAlgebra_lemma_5 o) (lieAlgebra_lemma_6 o) (lieAlgebra_lemma_7 o) (specialDomainsAdmissible_of_open o)
theorem modularForm_lemma_1 (o : Open) : SiegelZilberPink.T1 :=
  SiegelZilberPink.WeaklySpecialDomains.T1_of (lieAlgebra_lemma_6 o) (lieAlgebra_lemma_7 o) (lieAlgebra_lemma_8 o) (modularForm_aux_lemma_1 o) (modularForm_aux_lemma_2 o) (modularForm_aux_lemma_3 o)
theorem modularForm_lemma_2 (o : Open) : SiegelZilberPink.T2 :=
  SiegelZilberPink.WeaklySpecialDomains.T2_of (rational_symplectic_action_properties_of_open o) (lieAlgebra_lemma_9 o) (specialDomainsAdmissible_of_open o) (theta_properties_at_good_level o) (mod_of_open o) (weaklySpecialAlgebraicity_of_open o) (commutativeAlgebra_lemma_1 o) (commutativeAlgebra_lemma_2 o) (commutativeAlgebra_lemma_4 o) (abstractSpace_lemma_7 o) (modularForm_aux_lemma_0 o) (modularForm_lemma_1 o)
theorem modularForm_lemma_3 (o : Open) : SiegelZilberPink.T3 :=
  SiegelZilberPink.WeaklySpecialDomains.T3_of (rational_symplectic_action_properties_of_open o) (transportOfStructure_of_open o) (theta_properties_at_good_level o) (zeroSetTransport_holds o) (modularForm_aux_lemma_0 o)
theorem modularForm_lemma_4 (o : Open) : SiegelZilberPink.T4 :=
  SiegelZilberPink.WeaklySpecialDomains.T4_of (rational_symplectic_action_properties_of_open o) (lieAlgebra_lemma_9 o) (specialDomainsAdmissible_of_open o) (transportOfStructure_of_open o) (lieAlgebra_lemma_13 o) (reducedIntegralTensorBound_of_open o) (theta_properties_at_good_level o) (modularForm_aux_lemma_0 o) (modularForm_lemma_2 o) (modularForm_lemma_3 o)
theorem genericPointExists_of_open (o : Open) : SiegelZilberPink.F.GenericPointExists :=
  SiegelZilberPink.F.genericPointExists_of (complexAutExtension_of_open o)
theorem abstractSpace_lemma_2 (o : Open) : SiegelZilberPink.F.P2 :=
  SiegelZilberPink.F.P2_of (commutativeAlgebra_lemma_1 o) (commutativeAlgebra_lemma_2 o) (commutativeAlgebra_lemma_4 o) (abstractSpace_lemma_1 o) (genericPointExists_of_open o)
theorem abstractSpace_lemma_3 (o : Open) : SiegelZilberPink.F.P3 :=
  SiegelZilberPink.F.P3_of (abstractSpace_lemma_7 o) (zeroSetTransport_holds o) (commutativeAlgebra_lemma_4 o) (commutativeAlgebra_lemma_3 o) (abstractSpace_lemma_2 o)
theorem rationalSpecialisation_of_open (o : Open) : SiegelZilberPink.F.RationalSpecialisation :=
  SiegelZilberPink.F.rationalSpecialisation_of (homomorphismExtension_of_open o)
theorem abstractSpace_lemma_4 (o : Open) : SiegelZilberPink.F.P4 :=
  SiegelZilberPink.F.P4_of (rationalSpecialisation_of_open o) (commutativeAlgebra_lemma_2 o) (commutativeAlgebra_lemma_3 o) (abstractSpace_lemma_1 o) (abstractSpace_lemma_2 o) (abstractSpace_lemma_3 o)
theorem abstractSpace_lemma_5 (o : Open) : SiegelZilberPink.F.P5 :=
  SiegelZilberPink.F.P5_of (complexAutOfAlgIndependent_of_open o) (abstractSpace_lemma_3 o)
theorem abstractSpace_lemma_6 (o : Open) : SiegelZilberPink.F.P6 :=
  SiegelZilberPink.F.P6_of (abstractSpace_lemma_7 o) (commutativeAlgebra_lemma_1 o) (commutativeAlgebra_lemma_2 o) (commutativeAlgebra_lemma_4 o) (abstractSpace_lemma_2 o) (abstractSpace_lemma_3 o)
theorem formalFinitenessTheorem_of_open (o : Open) : SiegelZilberPink.F.FormalFinitenessTheorem :=
  SiegelZilberPink.F.formalFinitenessTheorem_of (complexAutExtension_of_open o) (complexAutOfAlgIndependent_of_open o) (abstractSpace_lemma_7 o) (commutativeAlgebra_lemma_1 o) (commutativeAlgebra_lemma_2 o) (commutativeAlgebra_lemma_4 o) (commutativeAlgebra_lemma_3 o) (abstractSpace_lemma_2 o) (abstractSpace_lemma_3 o) (abstractSpace_lemma_4 o) (abstractSpace_lemma_5 o) (abstractSpace_lemma_6 o)
theorem abstractSpace_lemma_8 (o : Open) : SiegelZilberPink.F.N2 :=
  SiegelZilberPink.F.N2_of (abstractSpace_lemma_7 o)
theorem finiteOrbitQuotient_of_open (o : Open) : SiegelZilberPink.F.FiniteOrbitQuotient :=
  SiegelZilberPink.F.finiteOrbitQuotient_of (abstractSpace_lemma_7 o)
theorem size_lemma_7 (_o : Open) : SiegelZilberPink.S7 :=
  SiegelZilberPink.siegel_translations_and_compact_sets
theorem siegelSpace_lemma_12 (_o : Open) : SiegelZilberPink.ThetaUpperBound :=
  SiegelZilberPink.WeaklySpecialDomains.thetaUpperBound_holds
theorem siegelSpace_lemma_14 (o : Open) : SiegelZilberPink.FormPowerStabiliserInvariant :=
  SiegelZilberPink.WeaklySpecialDomains.formPowerStabiliserInvariant_of (rational_symplectic_action_properties_of_open o) (size_lemma_7 o) (theta_properties_at_good_level o) (siegelSpace_lemma_12 o)
theorem siegelSpace_lemma_15 (o : Open) : SiegelZilberPink.FormZeroSetThetaClosed :=
  SiegelZilberPink.WeaklySpecialDomains.formZeroSetThetaClosed_of (complex_structure_properties_of_open o) (specialDomainsAdmissible_of_open o) (theta_properties_at_good_level o) (cone_of_open o)
theorem norm_of_open (o : Open) : SiegelZilberPink.ModularFormNorm :=
  SiegelZilberPink.WeaklySpecialDomains.modularFormNorm_of (rational_symplectic_action_properties_of_open o)
theorem siegelSpace_lemma_16 (o : Open) : SiegelZilberPink.ClosedSetFormsComparison :=
  SiegelZilberPink.WeaklySpecialDomains.closedSetFormsComparison_of (rational_symplectic_action_properties_of_open o) (theta_properties_at_good_level o) (commutativeAlgebra_lemma_3 o) (siegelSpace_lemma_14 o) (siegelSpace_lemma_15 o) (norm_of_open o)
theorem siegelSpace_lemma_17 (o : Open) : SiegelZilberPink.ModularFormModelSound :=
  SiegelZilberPink.WeaklySpecialDomains.modularFormModelSound_of (complex_structure_properties_of_open o) (rational_symplectic_action_properties_of_open o) (specialDomainsAdmissible_of_open o) (theta_properties_at_good_level o) (mod_of_open o) (weaklySpecialAlgebraicity_of_open o) (commutativeAlgebra_lemma_4 o) (abstractSpace_lemma_7 o) (abstractSpace_lemma_8 o) (finiteOrbitQuotient_of_open o) (modularForm_aux_lemma_0 o) (siegelSpace_lemma_16 o)
theorem zilberPink_of_open (o : Open) : SiegelZilberPink.ZilberPink :=
  SiegelZilberPink.top_of (red_of_open o) (goodLevelExists_of_open o) (galoisMarkingExists_of_open o) (axSchanuelOnArc_holds o) (pointCountLevelAfterConstant_of_open o) (complexity_bound_of_open o) (mod_of_open o) (modularForm_aux_lemma_0 o) (cmPointsDenseAlgebraic_holds o) (modularForm_lemma_4 o) (abstractSpace_lemma_3 o) (formalFinitenessTheorem_of_open o) (siegelSpace_lemma_17 o)

theorem zilberPink : SiegelZilberPink.ZilberPink := zilberPink_of_open ⟨⟩

end SiegelZilberPinkAssembly
