import AbcConjecture.NumberFields.Torelli.Curve.Assembly
import AbcConjecture.NumberFields.Torelli.Curve.Meromorphic.Pushforward
import AbcConjecture.NumberFields.Torelli.Curve.Analysis.Pullback
import AbcConjecture.NumberFields.Torelli.Curve.Analysis.PullbackIntegral
import AbcConjecture.NumberFields.Torelli.Curve.Osgood
import AbcConjecture.NumberFields.Torelli.Curve.Analysis.SeveralVariables
import AbcConjecture.NumberFields.Torelli.Curve.FamilyZeroSums
import AbcConjecture.NumberFields.Torelli.Curve.RiemannRoch.PointDivisors
import AbcConjecture.NumberFields.Torelli.Curve.RiemannRoch.AvoidTranslates
import AbcConjecture.NumberFields.Torelli.Curve.RiemannRoch.Places
import AbcConjecture.NumberFields.Torelli.Curve.RiemannRoch.Theorem
import AbcConjecture.NumberFields.Torelli.Curve.RiemannRoch.Degree
import AbcConjecture.NumberFields.Torelli.Curve.RiemannRoch.DivisorClasses
import AbcConjecture.NumberFields.Torelli.Curve.Sys
import AbcConjecture.NumberFields.Torelli.Curve.RiemannRoch.Descent
import AbcConjecture.NumberFields.Torelli.Curve.RiemannRoch.Martens
import AbcConjecture.NumberFields.Torelli.Curve.CurvesInTori.LatticeOperatorTrace
import AbcConjecture.NumberFields.Torelli.Curve.CurvesInTori.LatticeIdempotents
import AbcConjecture.NumberFields.Torelli.Curve.Analysis.Stokes
import AbcConjecture.NumberFields.Torelli.Curve.Analysis.IntegrationByParts
import AbcConjecture.NumberFields.Torelli.Curve.Meromorphic.Fibres
import AbcConjecture.NumberFields.Torelli.Curve.Analysis.LogarithmicPoles
import AbcConjecture.NumberFields.Torelli.Curve.Analysis.Green
import AbcConjecture.NumberFields.Torelli.Curve.Analysis.DirichletIntegral
import AbcConjecture.NumberFields.Torelli.Curve.Meromorphic.Field
import AbcConjecture.NumberFields.Torelli.Curve.Sections.Level
import AbcConjecture.NumberFields.Torelli.Curve.CurvesInTori.LocalLifts
import AbcConjecture.NumberFields.Torelli.Curve.CurvesInTori.Lift
import AbcConjecture.NumberFields.Torelli.Curve.CurvesInTori.Embedded
import AbcConjecture.NumberFields.Torelli.Curve.CurvesInTori.CurveClass
import AbcConjecture.NumberFields.Torelli.Curve.CurvesInTori.MinimalInFactor
import AbcConjecture.NumberFields.Torelli.Curve.Sections.Zeros
import AbcConjecture.NumberFields.Torelli.Curve.Sections.LogNorm
import AbcConjecture.NumberFields.Torelli.Curve.Sections.LogDerivative
import AbcConjecture.NumberFields.Torelli.Curve.Meromorphic.Automorphisms
import AbcConjecture.NumberFields.Torelli.Curve.Meromorphic.EnoughFunctions
import AbcConjecture.NumberFields.Torelli.Curve.Meromorphic.MittagLefflerForms
import AbcConjecture.NumberFields.Torelli.Curve.Meromorphic.MittagLefflerFunctions
import AbcConjecture.NumberFields.Torelli.Curve.Meromorphic.Sheets
import AbcConjecture.NumberFields.Torelli.Curve.Meromorphic.PolarParts
import AbcConjecture.NumberFields.Torelli.Curve.Analysis.LocalDolbeault
import AbcConjecture.NumberFields.Torelli.Curve.Analysis.Poisson
import AbcConjecture.NumberFields.Torelli.Curve.Sections.ResidueSum
import AbcConjecture.NumberFields.Torelli.Curve.Sections.NearbyZeros
import AbcConjecture.NumberFields.Torelli.Curve.Sections.LocalZeroSum
import AbcConjecture.NumberFields.Torelli.Curve.Sections.ZeroSum
import AbcConjecture.NumberFields.Torelli.Curve.MinimalClass.Cycles
import AbcConjecture.NumberFields.Torelli.Curve.Sections.SimpleZeros
import AbcConjecture.NumberFields.Torelli.Curve.MinimalClass.ThetaVanishing
import AbcConjecture.NumberFields.Torelli.Curve.MinimalClass.ThetaZeros
import AbcConjecture.NumberFields.Torelli.Curve.MinimalClass.RiemannConstant
import AbcConjecture.NumberFields.Torelli.Curve.Sections.AbelProductsTranslates
import AbcConjecture.NumberFields.Torelli.Curve.MinimalClass.CanonicalDivisors
import AbcConjecture.NumberFields.Torelli.Curve.MinimalClass.AbelTheorem
import AbcConjecture.NumberFields.Torelli.Curve.CurvesInTori.Hodge
import AbcConjecture.NumberFields.Torelli.Curve.MinimalClass.ClassicalTheory
import AbcConjecture.NumberFields.Torelli.Curve.MinimalClass.Albanese
import AbcConjecture.NumberFields.Torelli.Curve.MinimalClass.RiemannTorelli
import AbcConjecture.NumberFields.Torelli.Curve.Hyperelliptic.SymmetricPosition
import AbcConjecture.NumberFields.Torelli.Curve.Hyperelliptic.Involution
import AbcConjecture.NumberFields.Torelli.Curve.Hyperelliptic.TwoSimplePoles
import AbcConjecture.NumberFields.Torelli.Curve.Hyperelliptic.EvenFunctions
import AbcConjecture.NumberFields.Torelli.Curve.Hyperelliptic.DoubleCover
import AbcConjecture.NumberFields.Torelli.Curve.Analysis.EnergyBound

namespace AbcNumberFields.Torelli

theorem curveStages : CurveStages :=
  ⟨@pushforwardLemmas_holds, @surfaceIsoLemmas_holds, @surfaceIsoIntegralLemmas_holds, @osgoodLemmas_holds, @parameterLemmas_holds, @discSumLemmas_holds,
    @multisetDivisorLemmas_holds, @avoidanceLemmas_holds, @functionFieldPlaceLemmas_holds, @riemannRochLemmas_holds, @divisorDegreeLemmas_holds, @divisorClassLemmas_holds,
    @curve_lemma1, @classSystemDescentLemmas_holds, @martensLemmas_holds, @traceAmGmLemmas_holds, @orthogonalIdempotentLemmas_holds, @surfaceStokesLemmas_holds,
    @integrationByPartsLemmas_holds, @surfaceFibreLemmas_holds, @logSingularFunctionLemmas_holds, @greenFormulaLemmas_holds, @dirichletIntegralLemmas_holds, @functionFieldExistenceLemmas_holds,
    @thetaLevelLemmas_holds, @curveLocalLiftLemmas_holds, @curveLiftLemmas_holds, @curveEmbeddingLemmas_holds, @curveClassLemmas_holds, @minimalCurveRestrictionLemmas_holds,
    @sectionZerosLemmas_holds, @logNormSectionLemmas_holds, @logDerivFunctionLemmas_holds, @functionFieldValueLemmas_holds, @enoughFunctionsLemmas_holds, @mittagLefflerFormLemmas_holds,
    @mittagLefflerFunctionLemmas_holds, @sheetSeparationLemmas_holds, @polarPartLemmas_holds, @localDelBarSolutionLemmas_holds, @surfacePoissonLemmas_holds, @residueSumLemmas_holds,
    @zeroContinuationLemmas_holds, @localZeroSumLemmas_holds, @curveZeroSumLemmas_holds, @curveSplittingLemmas_holds, @curveSimpleLemmas_holds, @riemannVanishingLemmas_holds,
    @riemannConstantLemmas_holds, @allHolomorphicFormsLemmas_holds, @abelSufficiencyLemmas_holds, @canonicalDivisorLemmas_holds, @abelTheoremLemmas_holds, @curveHodgeLemmas_holds,
    @oneCurveLemmas_holds, @albaneseLemmas_holds, @riemannTorelliLemmas_holds, @curveSymmetryLemmas_holds, @curveInvolutionLemmas_holds, @involutionOddLemmas_holds,
    @involutionEvenLemmas_holds, @hyperellipticLemmas_holds, @energyBoundLemmas_holds⟩

instance uptoEnergy : UptoEnergy := curveStages.all

end AbcNumberFields.Torelli
