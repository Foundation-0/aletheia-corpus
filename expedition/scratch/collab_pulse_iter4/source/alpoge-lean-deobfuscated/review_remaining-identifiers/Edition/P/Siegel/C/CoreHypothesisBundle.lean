/- Reading edition
Bundles the many analytic, algebraic and arithmetic input propositions into a core
structure and derives from it the monodromy Lie algebra statement and the analytic arc Lie
algebra bound.
-/

import Mathlib
import P.Siegel.C.CoverLieAndRepresentationAssembly
import P.Siegel.F.FibreInterpolationAndFinalBranch
import P.Siegel.A.AlgebraicityCongruenceAndAssembly
import P.Siegel.E.EquivariantDerivativeAndAdmissibleAlgebra
import P.Siegel.M.ModerateGrowthSubalgebra
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure Core : Prop where
  u1 : hNeg
  hLeMul3 : InverseDetDerivFromCalculus
  hFirstCond : hOneLeJ
  hSum8 : hLambdaBounds
  action_identities_hold : ActionCocycleFromCalculus
  hStep53 : SiegelAnalyticityFromInputs
  hFixed53 : ComplexStructureDerivFromInputs
  hUniform12 : AdjointRepresentationFromInputs
  hsum : BlockDiagonalRepresentation
  projected_imaginary_flow_bound : ProjectionTraceNonneg
  k1_2 : prime_ideal_trdeg_properties
  hMulDBound : LaplacianBasicFacts
  k2 : ConstancyFromLaplacianFacts
  hLogMulDLe : SchwarzPickUpperHalfPlane
  hLower8 : ImagBoundFromSchwarzPick
  c0 : ArithmeticComputability
  hUniformizationInput : InverseFunctionTheorem2
  hAuxResult : LocalSolutionFromImplicit
  hEntropyLe3 : CompactFundamentalSet
  hEntropyAux : SectionCoverFromInputs
  c1 : SolutionCoverFromInputs
  hUniformization : PolynomialComplementConnected
  hAnalyticInput2 : ComponentCoverFromAction
  hRecursiveBound : CoverSurjectiveFromConnected
  hModelInput : IdentityPrincipleFromAction
  coveringMap_holds : CoveringMapFromAction
  analyticContinuation_holds : LiftingFromCoveringMap
  hThetaMulLe : IntegralLatticeBasisExists
  hThetaMulUpper : LogGramDetFromInputs
  hOperatorInput : CuspLogBoundFromInputs
  hAnalyticAux3 : ConstancyFromInputs
  hUniformizationAux : AnalyticLevelSection
  hAnalyticControl : SpanRigidityFromInputs
  hMatrixInput4 : RealSpanRationalCriterion
  hMatrixAux3 : MultiplicityBound
  hRigidity : RationalLieSubalgebraExists
  routingDepth : RealSpanLieClosure
  a3 : hHost
  hDerivationInput : ConstantFinrankOnConnected
  hDescentInput : FinrankBoundFromInputs
  hShiftEq11 : hFamilyBound2
  n0 : hPos13
  n1 : hNPos4
  hInputA2 : relationFromInverseFunction
  hRayInput : algebraicityFromClosure
  hUniformization2 : existsTranscendenceBasis
  hAnalyticInput3 : existsSeparableSystem
  hPeriod2 : derivativeAlgebraicityFromInputs
  hPeriod3 : EvaluationBoundFromTransfer
  hAnalyticComparison : ImplicitDataFromInputs
  hComparisonAux3 : SectionDataFromInputs
  hSmallInput : SectionDataPropertiesFromInputs
  hSmall : TransitionMatrixFromInputs
  exists_injective_family_of_distinct_fibers : importedConstantZero
  hUniform4 : logDerivPropsFromCalculus
  hPeriodic3 : localFrameFromInputs
  hMonodromy : spanConstancyFromODE
  b1 : logDerivLieAlgebraFromInputs
  b2 : monodromyMembershipFromInputs
  hFrame11 : FlagDerivativeVanishingFromInputs
  hFrameBound2 : normSliceDecomposition
  t1 : CoverInertConjugateImplication
  t2 : hMulLe17
  hEstimate13 : CommutatorStabilityPropagationFromInputs
structure ImportedModel : Prop where
  hUniformizationBound : ExpSeriesAnalyticity
  hHeightInput : ThetaAnalyticFromExpSeries
  hCommonInput : ThetaGrowthFromAnalytic
  hLinearVanish : RationalVanishingIdentity
  hLayerInput : GrowthSubalgebraFromAction
  hLayeredIndex : SizeBoundsFromInputs
  hWittFamily : periodicity
  hFamilyInput2 : ThetaTransformationFromInputs
  hFamilyAux9 : GradientNondegeneracyFromInputs
  hTermDOne : AutomorphicMatrixFromInputs
  hBoundOne2 : ThetaModularityFromAux
  base_ad_cube_mul_vec : RatioImmersionFromInputs
  rho_inv_mul_rho : conjugationReduction
  full : PeriodLieAlgebraFromInputs
  hModelAux3 : ZeroProductFromIdentityPrinciple
  f1 : pairedRowProduct
  f2 : BinaryField
  hCombined3 : LocalSectionFromInputs
  hSpec12 : ThetaPolynomialCorrespondence
  hWeight4 : PrimeIdealRealizationFromInputs

theorem Core.canonicalHeightBound_of_core (r : Core) : CanonicalHeightBoundForInducedHom :=
  induced_hom_bound_of_inputs r.u1 r.hLeMul3 r.hFirstCond r.hSum8 r.action_identities_hold r.hStep53 r.hFixed53 r.hUniform12 r.hsum r.projected_imaginary_flow_bound r.k1_2 r.hMulDBound r.k2 r.hLogMulDLe r.hLower8 r.hUniformization r.hRecursiveBound r.hModelInput
    r.coveringMap_holds r.analyticContinuation_holds r.hThetaMulLe r.hThetaMulUpper r.hOperatorInput r.hAnalyticAux3 r.hUniformizationAux r.hAnalyticControl lattice_bound_on_cover representation_bound_on_cover r.hMatrixInput4 r.hMatrixAux3 r.hRigidity monodromy_lie_algebra_of_inputs
theorem Core.analytic_arc_lie_bound (r : Core) : analyticArcLieAlgebraBound :=
  analytic_arc_lie_bound_of_inputs r.canonicalHeightBound_of_core r.u1 r.hLeMul3 r.hFirstCond r.hSum8 r.action_identities_hold r.hStep53 r.c0 r.hUniformizationInput r.hAuxResult r.hEntropyLe3 r.hEntropyAux r.c1 r.hAnalyticInput2 r.hModelInput r.hRigidity r.routingDepth r.a3
    r.hDerivationInput r.hDescentInput r.n0 r.n1 r.hInputA2 r.hRayInput r.hUniformization2 r.hAnalyticInput3 r.hPeriod2 r.hPeriod3 r.hAnalyticComparison r.hComparisonAux3 r.hSmallInput r.hSmall r.exists_injective_family_of_distinct_fibers r.hUniform4 r.hPeriodic3 r.hMonodromy r.b1
    r.b2 r.hFrame11 r.hFrameBound2 r.t1 r.t2 r.hEstimate13 uniform_level_bound3 lie_bound_of_level_bound arc_lie_bound_assembly
theorem Core.hConv2 (r : Core) : MinimalLieSubalgebraCriterion :=
  have hStep53 := r.hStep53 r.u1 r.hFirstCond r.hSum8
  lie_subalgebra_bound_on_cover r.hFirstCond hStep53 (r.hFixed53 r.u1 r.hFirstCond hStep53) (r.hAnalyticControl hStep53 (r.hModelInput (r.action_identities_hold r.u1))) r.routingDepth r.hDerivationInput r.hShiftEq11

theorem uniformization_and_filtration_of_core (r : Core) (s : ImportedModel) (is_galois_of_algebraic_alg_closed : GaloisCompositionAndLevelFourAction) (grading_rep : FrobeniusGradingExists) (a2 : Siegel2.SecondAuxIndex) (a7 : ConeVanishingIdealPrimeDependence) (loc : LocalLogApproximationAndSeparation) (fill : AlgebraicLocusFromLocalCharts) :
    Siegel2.AnalyticUniformization ∧ Siegel2.PrimeFiltrationFamily :=
  have hStep53 := r.hStep53 r.u1 r.hFirstCond r.hSum8
  have hAux := r.action_identities_hold r.u1
  have hAuxResult := r.hAuxResult r.c0 r.hUniformizationInput
  have c := frame_chart_and_uniformization_of_inputs is_galois_of_algebraic_alg_closed grading_rep a2 a7 loc r.u1 r.hFirstCond r.hSum8 hAux hStep53 r.hMatrixInput4 r.hMatrixAux3 (r.hDescentInput r.hFirstCond) r.n0 s.hUniformizationBound s.hHeightInput s.hCommonInput
    s.hLinearVanish s.hLayerInput s.hLayeredIndex s.hWittFamily s.hFamilyInput2 s.hFamilyAux9 s.hTermDOne s.hBoundOne2 s.base_ad_cube_mul_vec s.rho_inv_mul_rho s.full exists_nonzero_relation_of_inputs theta_form_construction_proof arithmetic_bound_of_inputs
    action_derivative_from_inputs admissible_algebra_step_of_inputs admissible_function_result_of_inputs frame_chart_proof
  ⟨uniformization_proof grading_rep r.hSum8 r.routingDepth (r.hEstimate13 r.hFirstCond hStep53 r.hDerivationInput) c.1 r.analytic_arc_lie_bound,
    prime_filtration_family_of_inputs grading_rep fill r.hSum8 hAux c.2.2 c.2.1 r.canonicalHeightBound_of_core r.hConv2 r.hUniformization2 r.hAnalyticInput3 (r.c1 hAux hAuxResult (r.hEntropyAux hAuxResult r.hEntropyLe3))
      (r.hEntropyAux hAuxResult r.hEntropyLe3) r.hUniformization (r.hAnalyticInput2 hAux) (r.hModelInput hAux) s.hModelAux3 s.f1 s.f2 s.hCombined3 algebraic_closure_step zero_locus_fibre_assembly s.hSpec12 s.hWeight4
      final_branch_from_inputs2⟩

end Siegel2.AnalyticUniformization
