/- Reading edition
Defines numerical constants by choice from existential bound statements, one for each
auxiliary hypothesis, so later assemblies can reference the witnessed values directly.
-/

import P.SpecialPoints.G.GaloisTraceDescentConstants
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.SpecialPoints.P.PowerBoundsForNaturalPolynomials
import P.PureShimura.M.ModularJetAlgebraStatementFramework
import P.PureShimura.S.SymmetricDomainKernelAndMetricAxioms

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.EffectiveStabilizerBounds.C
open PureShimura2 Setup6
open SubdataAndModularForms (hasBoundedRepresentationData)
variable (S : Scheme2) (D : Datum2) (n : ℕ)
def firstScheduleConst := rowSchedule fun h : Auxiliary56.transcendentalRatioDiscVariation => h n
def secondScheduleConst := rowSchedule fun h : Auxiliary56.polynomialActionDataExists => h n
def specScheduleConst := rowSchedule fun h : Auxiliary56.SubgroupClosureAndRationality S => h n
def specAuxScheduleConst := rowSchedule fun h : Auxiliary56.uniformTraceDescentCondition S => h n
def analyticDimensionBound2 := rowSchedule fun h : Auxiliary56.analyticDimensionBound S => h n
def eventuallyPeriodicConst := rowSchedule fun h : AlgebraicIdempotentExists.modularFormSpanningBound => h n
def numericalBound := rowSchedule fun h : SubdataAndModularForms.NumericalBounds => h n
def scaledLocalChartBound := rowSchedule fun h : SubdataAndModularForms.RankStatement => h n
def uniformAuxiliaryChartBound := rowSchedule fun h : SubdataAndModularForms.uniformAuxiliaryChartBounds => h n
def geometricStabilizerBound := rowSchedule fun h : GeometricPointStabilizers.ThetaHeightUnderHeckeBound S ∧ hasBoundedRepresentationData D => h.1 D h.2
def periodicStabilizerConst := rowSchedule fun h : AlgebraicIdempotentExists.HeckeTranslateZeroStatement S ∧ hasBoundedRepresentationData D => h.1 D h.2
def thetaComparisonBound := rowSchedule fun h : Auxiliary56.consequencesOfThetaComparison S ∧ hasBoundedRepresentationData D ∧ AlgebraicIdempotentExists.HasBoundedAnnihilatingPolynomial (S.C D) => h.1 D h.2.1 h.2.2 n
def indexedSchemeStabilizerBound2 := rowSchedule fun h : GeometricPointStabilizers.indexedSchemeStabilizerBound S ∧ hasBoundedRepresentationData D => h.1 D h.2 n
end PureShimuraBounds2.EffectiveStabilizerBounds.C
