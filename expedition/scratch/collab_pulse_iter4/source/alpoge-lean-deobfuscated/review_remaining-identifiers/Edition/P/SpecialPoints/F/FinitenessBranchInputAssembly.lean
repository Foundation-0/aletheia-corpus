/- Reading edition
Combines the stated geometric, coefficient descent and finiteness branch hypotheses to
establish the aggregate conclusion required by the core statements.
-/

import P.SpecialPoints.I.IteratedGrowthInputAssembly
import P.Siegel.S.SiegelReducedCoordinateBounds
import P.Siegel.T.ThetaLevelBoundsPart2

set_option autoImplicit false
namespace PureShimuraBounds2.CoreInputAssembly
theorem core_conclusion_of_finiteness_inputs (hSecondAuxIndex : Siegel2.SecondAuxIndex) (hAuxiliaryData : Siegel2.AnalyticRigidity) (hAnalyticData : Siegel2.AlgebraicLocusFromLocalCharts) (hGramDeterminantBounds : Siegel2.GramDeterminantBounds) (hAdaptedPolynomialBasis : Siegel2.AdaptedPolynomialBasis) (uniformSiegelLevelEstimates : PureShimuraBounds2.Ackermann2.uniformSiegelLevelEstimates)
    (hEntrywiseInput2 : PureShimura2.EntrywiseAnalyticAt.boundedFormsVanishAtCusps) (hEntrywiseInput : PureShimura2.EntrywiseAnalyticAt.finiteCover) (hProjectiveThetaInvariance : PureShimura2.EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hFiniteGeneration : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.FiniteMonomialChartCover)
    (hAnalyticFamily : PureShimura2.EntrywiseAnalyticAt.automorphicFormsClosure) (hAnalyticFactors : PureShimura2.EntrywiseAnalyticAt.localSliceParametrization) (hSideFactorFamily : PureShimura2.EntrywiseAnalyticAt.SideFactorFamily) (hDefiningMatrixInput : PureShimura2.FunctionalTranscendence.PeriodCoordinateTopology)
    (hDefiningMatrixHeight : PureShimura2.FunctionalTranscendence.DefiningMatrixHeightBound) (hFinitenessInput : PureShimura2.ThetaBaseExistence) (hGlobalSections : PureShimura2.E.GlobalSections2) (hSectionInput : PureShimura2.E.ArithmeticElementsLiftToSiegel) (hBranchF : PureShimura2.F.FiniteTranslatesMeetingReducedSet)
    (hPolynomialPerturbation : PureShimura2.F.SpecialLieStructure) (hCanonicalHeights : PureShimura2.F.CanonicalHeights2) (hSymplecticDiagonalization : PureShimura2.LinearGroup.BoundedSymplecticDiagonalization) (hAuxiliaryGenerator : PureShimura2.LinearGroup.WronskianNonvanishing) (hFiniteGrowth : PureShimura2.FiniteGrowthAlgebra.invariantSubspaceClosed)
    (hFiberFactorization : PureShimura2.heightSubmodule.AuxiliaryPolynomialExistence4) (hBranchH : PureShimura2.H.FiniteSiegelCellCover) (hLieInput : PureShimura2.Lie.PeriodDomainCompatibility) (hAnalyticFrame : PureShimura2.Lie.AnalyticFrameCoordinates)
    (hLieComparison : PureShimura2.Lie.Comparison2) (hDomainAutomorphisms : PureShimura2.N.domainAutomorphismProperties) (hFrobeniusPrime : PureShimura2.N.BoundedFrobeniusPrime) (hBinaryPolynomial : PureShimura2.BinaryPolynomial2.WeylCompleteReducibility)
    (hFinitenessBasis : PureShimura2.AdaptedPolynomialBasis) (hUniformGenusBound : PureShimura2.UniformGenusBound) (hLocalProductInput : PureShimura2.HasLocalProductExpansion.LocalWeakSpecialCharts) (hBoundedRepresentatives : PureShimura2.HasLocalProductExpansion.boundedRepresentatives) (hLocalHeightBound : PureShimura2.HasLocalProductExpansion.AlgebraicRelationProperty)
    (hLocalProductInput2 : PureShimura2.HasLocalProductExpansion.WeakSpecialTranscendenceBound) (hProfileInput : PureShimura2.Z.BoundedQuotientIntegralOver) (hAdaptedProfileScheme : PureShimura2.Z.AdaptedProfileScheme) : CoreSiegelAndProjectionInputs :=
  ⟨hSecondAuxIndex, hAuxiliaryData, hAnalyticData, hGramDeterminantBounds, hAdaptedPolynomialBasis, Siegel2.N.level_divisibility_consequences, uniformSiegelLevelEstimates, Siegel2.N.siegel_reduction_bounds, hEntrywiseInput2, hEntrywiseInput, hProjectiveThetaInvariance,
    hFiniteGeneration, hAnalyticFamily, hAnalyticFactors, hSideFactorFamily, hDefiningMatrixInput, hDefiningMatrixHeight, hFinitenessInput, hGlobalSections, hSectionInput, hBranchF,
    hPolynomialPerturbation, hCanonicalHeights, hSymplecticDiagonalization, hAuxiliaryGenerator, hFiniteGrowth, hFiberFactorization, hBranchH, hLieInput, hAnalyticFrame, hLieComparison,
    hDomainAutomorphisms, hFrobeniusPrime, hBinaryPolynomial, hFinitenessBasis, hUniformGenusBound, hLocalProductInput, hBoundedRepresentatives, hLocalHeightBound, hLocalProductInput2, hProfileInput,
    hAdaptedProfileScheme⟩
end PureShimuraBounds2.CoreInputAssembly
