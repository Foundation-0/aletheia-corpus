/- Reading edition
Combines valuation, derivation and finiteness inputs to establish integrality, an
exclusion for intermediate fields, finiteness of solution parameters and failure of
density.
-/

import P.Arithmetic.D.DiagonalCubicParameterCriteria

namespace ArithmeticCore.DiagonalCubicParameters

def IntegralityOfCubicRatioSquareObstruction : Prop :=
  CubicRatioSquareObstruction → Integral

def ParameterFinitenessOfHeightInput : Prop :=
  ImportedLogarithmicSpecialAck.FiniteIntegralRatioImage → FiniteSquareBoundParameters

def SolutionFinitenessOfValuationBounds : Prop :=
  SolutionValuationSquareBound → FiniteSquareBoundParameters → FiniteSolutionParameters

def SolutionNonDensityReduction : Prop :=
  Integral → FiniteSolutionParameters → SexticDiagonalCubicSolutionNonDensity

def DerivationIntegralityExtensionReduction : Prop :=
  ImportedLogarithmicSpecialAck.AlgebraicLogDifferentialMemSpan → DerivationIntegralityUnderAlgebraicExtension

def QuarticDerivationReduction : Prop :=
  TranscendentalUniformizer → RadicalUniformizerTransfer → QuadraticUniformizerPreservation → DerivationIntegralityUnderAlgebraicExtension → QuarticRadicalDerivationIntegrality

def JacobianBoundOfLocalFrame : Prop :=
  ImportedLogarithmicSpecialAck.ExistsMaximalLogJacobian → UniformJacobianDenominator

def ValuativeFormsAlgebraicityReduction : Prop :=
  ImportedLogarithmicSpecialAck.WedgeIndependenceAndEvaluation → ImportedLogarithmicSpecialAck.ExistsMaximalLogJacobian → UniformJacobianDenominator → ValuativeFormsAlgebraicityCriterion

def AlgebraicityOverParameterReduction : Prop :=
  ImportedLogarithmicSpecialAck.ExistsMaximalLogJacobian → DivisorialComap → SubfieldUniformizerDichotomy → DerivationIntegralityUnderAlgebraicExtension → QuarticRadicalDerivationIntegrality → ValuativeFormsAlgebraicityCriterion → TwoQuarticPresentations → ValuativeFormsAlgebraicOverParameter

def RelativeClosureOfCubicRatio : Prop :=
  CubicRatioSquareObstruction → ParameterFieldRelativelyClosed

def DivisorialPowerObstructionReduction : Prop :=
  TranscendentalUniformizer → RadicalUniformizerTransfer → QuadraticUniformizerPreservation → DivisorialPowerObstruction

def UniformizerExclusionReduction : Prop :=
  ImportedLogarithmicSpecialAck.WedgeIndependenceAndEvaluation → ImportedLogarithmicSpecialAck.ExistsMaximalLogJacobian → TranscendentalUniformizer → DerivationIntegralityUnderAlgebraicExtension → UniformizerPluriformExclusion

def UniversalSolutionExclusionReduction : Prop :=
  TranscendentalUniformizer → SubfieldUniformizerDichotomy → ValuativeFormsAlgebraicOverParameter → ParameterFieldRelativelyClosed → CompatibleValuationExtension → DivisorialPowerObstruction → UniformizerPluriformExclusion → UniversalSolutionExclusion

structure SolutionAndUniformizerSteps : Prop where
  initialInput4 : CubicRatioSquareObstruction
  integral : IntegralityOfCubicRatioSquareObstruction
  rigidityInput : SolutionValuationSquareBound
  specializationInput2 : ParameterFinitenessOfHeightInput
  rigidityCriterion : SolutionFinitenessOfValuationBounds
  integrality6 : SolutionNonDensityReduction
  globalInput2 : TranscendentalUniformizer
  radical : RadicalUniformizerTransfer
  auxiliaryInput4 : QuadraticUniformizerPreservation
  frameInput3 : DivisorialComap
  verticalInput : SubfieldUniformizerDichotomy
  algClosureFact : DerivationIntegralityExtensionReduction
  quarticReduction : QuarticDerivationReduction
  frameConsequence : JacobianBoundOfLocalFrame
  vertical : ValuativeFormsAlgebraicityReduction
  localInput5 : TwoQuarticPresentations
  verticalStep : AlgebraicityOverParameterReduction
  initialConsequence : RelativeClosureOfCubicRatio
  multiplicityInput : CompatibleValuationExtension
  multiplicity : DivisorialPowerObstructionReduction
  frameStep : UniformizerExclusionReduction
  combinedResult : UniversalSolutionExclusionReduction

theorem conclusions_of_inputs_and_proofs (s : SolutionAndUniformizerSteps)
    (heightTail : ImportedLogarithmicSpecialAck.FiniteIntegralRatioImage)
    (closureModelStep : ImportedLogarithmicSpecialAck.AlgebraicLogDifferentialMemSpan)
    (localFrame : ImportedLogarithmicSpecialAck.ExistsMaximalLogJacobian)
    (evaluation : ImportedLogarithmicSpecialAck.WedgeIndependenceAndEvaluation) :
    Integral ∧ UniversalSolutionExclusion ∧ FiniteSolutionParameters ∧ SexticDiagonalCubicSolutionNonDensity := by
  have initialInput4 : CubicRatioSquareObstruction :=
    s.initialInput4
  have integral : Integral :=
    s.integral initialInput4
  have rigidityInput : SolutionValuationSquareBound :=
    s.rigidityInput
  have specializationInput2 : FiniteSquareBoundParameters :=
    s.specializationInput2 heightTail
  have rigidityCriterion : FiniteSolutionParameters :=
    s.rigidityCriterion rigidityInput specializationInput2
  have integrality6 : SexticDiagonalCubicSolutionNonDensity :=
    s.integrality6 integral rigidityCriterion
  have globalInput2 : TranscendentalUniformizer :=
    s.globalInput2
  have radical : RadicalUniformizerTransfer :=
    s.radical
  have auxiliaryInput4 : QuadraticUniformizerPreservation :=
    s.auxiliaryInput4
  have frameInput3 : DivisorialComap :=
    s.frameInput3
  have verticalInput : SubfieldUniformizerDichotomy :=
    s.verticalInput
  have algClosureFact : DerivationIntegralityUnderAlgebraicExtension :=
    s.algClosureFact closureModelStep
  have quarticReduction : QuarticRadicalDerivationIntegrality :=
    s.quarticReduction globalInput2 radical auxiliaryInput4 algClosureFact
  have frameConsequence : UniformJacobianDenominator :=
    s.frameConsequence localFrame
  have vertical : ValuativeFormsAlgebraicityCriterion :=
    s.vertical evaluation localFrame frameConsequence
  have localInput5 : TwoQuarticPresentations :=
    s.localInput5
  have verticalStep : ValuativeFormsAlgebraicOverParameter :=
    s.verticalStep localFrame frameInput3 verticalInput algClosureFact quarticReduction vertical localInput5
  have initialConsequence : ParameterFieldRelativelyClosed :=
    s.initialConsequence initialInput4
  have multiplicityInput : CompatibleValuationExtension :=
    s.multiplicityInput
  have multiplicity : DivisorialPowerObstruction :=
    s.multiplicity globalInput2 radical auxiliaryInput4
  have frameStep : UniformizerPluriformExclusion :=
    s.frameStep evaluation localFrame globalInput2 algClosureFact
  have combinedResult : UniversalSolutionExclusion :=
    s.combinedResult globalInput2 verticalInput verticalStep initialConsequence multiplicityInput multiplicity frameStep
  exact ⟨integral, combinedResult, rigidityCriterion, integrality6⟩

end ArithmeticCore.DiagonalCubicParameters
