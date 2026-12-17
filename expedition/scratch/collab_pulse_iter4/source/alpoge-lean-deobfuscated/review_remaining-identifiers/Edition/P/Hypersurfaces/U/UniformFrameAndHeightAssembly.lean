/- Reading edition
Combines valuation compactness, logarithmic derivative, chart cover, and simultaneous
valuation assumptions with core reduction steps and curved metric existence to derive
uniform frame existence and five quantitative orbit and height finiteness consequences.
-/

import P.Hypersurfaces.E.EnergyAndLogarithmicChartStatements
import P.Hypersurfaces.A.ArithmeticHeightAndDescentStatements

namespace SmoothHypersurfaces2

structure ValuationLogChartInputs : Prop where
  first_component : ValuationCompactness
  valuationResult : LogDerivativeExpansion
  frameHeightBound : LogFrameSpecializationHeightBound
  preservingFields : FiniteLogDerivationChartCover
  companionInput : SimultaneousValuationBound

structure FrameImplications : Prop where
  elimination2 : EliminationExists
  substitutionLaws : SubstitutionLaws
  goodReduction2 : SubstitutionLaws → GoodReductionCriterion
  latticeInput : DerivationCriteria
  bounded_images_form_sublattice : ExistsDerivationStableFiniteModel
  minor2 : SubstitutionLaws → NonzeroTransDet
  lift : Lift
  liftCriterion : SubstitutionLaws → NonzeroTransDet → Lift → NormalizedFrameExists
  action3 : SubstitutionLaws → FrameDerivationRigidity
  base : SubstitutionLaws → DerivationCriteria → NormalizedFrameExists → FrameDerivationRigidity → Base
  desc : DerivationCriteria → FrameGluing
  radiusInput : FrameGluing → FrameOfAlgebraicClosure
  flow : PolynomialRadiusDerivationFlow
  gramEstimates : GramDeterminantEstimates
  positive : SubstitutionLaws → GramDeterminantEstimates → EnergyConditionOfTransversality
  energyInvariance : SubstitutionLaws → EnergySubstitutionInvariance
  coefficientMinorBound : GramDeterminantEstimates → EnergyCoefficientMinorBound
  derivativeGrowth : SubstitutionLaws → PolynomialRadiusDerivationFlow → NormalizedDerivativeGrowthBound
  chartEnergyBound : EliminationExists → SubstitutionLaws → GramDeterminantEstimates → NormalizedDerivativeGrowthBound → ChartEnergyDeterminantBound
  eliminationInput : EliminationExists → SubstitutionLaws → SmoothTransversalitySpecialization
  core : ExistsInvariantFormMetric → EliminationExists → SubstitutionLaws → GoodReductionCriterion → DerivationCriteria → ExistsDerivationStableFiniteModel → EnergyConditionOfTransversality → EnergySubstitutionInvariance → EnergyCoefficientMinorBound →
    ChartEnergyDeterminantBound → SmoothTransversalitySpecialization → FiniteLogDerivationChartCover → SimultaneousValuationBound → Core
  coefficientDerivativeMatrix : EliminationExists → SubstitutionLaws → GoodReductionCriterion → DerivationCriteria → Core → RelativeDerivativeDeterminantBounds
  partialDiagonalSum : EliminationExists → SubstitutionLaws → GoodReductionCriterion → NormalizedFrameExists → FrameDerivationRigidity → ValuationCompactness → FiniteLogReductionCharts
  integral_log_tensor_expansion : SubstitutionLaws → DerivationCriteria → FrameDerivationRigidity → Base → FrameOfAlgebraicClosure → LogDerivativeExpansion → RelativeDerivativeDeterminantBounds → FiniteLogReductionCharts → UniformFrameExistence
  patchState : BoundedDegreeSpecializationLifts
  heightInput : ValuationIntegralityCriteria
  sizeHeightComparison : SizeHeightComparison
  specialized_root_bound : SpecializedRootSizeBound
  specialize4 : SubstitutionLaws → BoundedDegreeSpecializationLifts → SizeHeightComparison → SpecializedRootSizeBound → TransformedCoefficientSizeTransfer
  heightDerivation : EliminationExists → SubstitutionLaws → GoodReductionCriterion → UniformFrameExistence → LogFrameSpecializationHeightBound → SizeHeightComparison → TransformedCoefficientSizeTransfer → GenericSpecializationSizeBound
  interp : GenericSpecializationSizeBound → UniformBoundStatement4
  base_bound : EliminationExists → SubstitutionLaws → ValuationIntegralityCriteria → IntegralScalingGradientBound
  substitutionBounds : SubstitutionLaws → ValuationChangeOfVariablesBounds
  complexSubstBounds : SubstitutionLaws → ComplexChangeOfVariablesBounds
  reduced : LatticeBasisCoordinateBound
  traceDual : ValuationIntegralityCriteria → TraceDualDenominatorBounds
  basisInput : TracePairingEmbeddingBound
  dualBasis : LatticeBasisCoordinateBound → TraceControlledMatrixSelection
  sectionFamily_exists : ValuationIntegralityCriteria → TraceControlledMatrixSelection → TraceDualDenominatorBounds → TracePairingEmbeddingBound → QuantitativeMatrixDescent
  localInput : BoundedGaloisExtensionDegree
  glue : BoundedMatrixApproximation
  transferCert : FiniteSIntegralMatrixCosets
  decomposition2 : SubstitutionLaws → ValuationIntegralityCriteria → SizeHeightComparison → IntegralScalingGradientBound → ValuationChangeOfVariablesBounds → ComplexChangeOfVariablesBounds → QuantitativeMatrixDescent → BoundedGaloisExtensionDegree → UniformBoundStatement4 → IntegralCoefficientBound
  first_effective_condition : SubstitutionLaws → ValuationIntegralityCriteria → SizeHeightComparison → IntegralCoefficientBound → SIntegralFormHeightBound
  second_effective_condition : SubstitutionLaws → ValuationIntegralityCriteria → IntegralScalingGradientBound → ValuationChangeOfVariablesBounds → ComplexChangeOfVariablesBounds → LatticeBasisCoordinateBound → IntegralCoefficientBound → IntegerFormCoefficientBound
  finiteness : SubstitutionLaws → ValuationIntegralityCriteria → IntegralScalingGradientBound → ValuationChangeOfVariablesBounds → FiniteSIntegralMatrixCosets → IntegralCoefficientBound → SIntegralOrbitFiniteness
  importedHypersurfaceSzpiroProof : EliminationExists → SubstitutionLaws → GoodReductionCriterion → ValuationIntegralityCriteria → SizeHeightComparison → BoundedMatrixApproximation → IntegralCoefficientBound → Szpiro2
  second_companion : Szpiro2 → EquivalentFormFiniteness

theorem uniform_frame_exists (hm : ExistsInvariantFormMetric) (l : FrameImplications) (x : ValuationLogChartInputs) : UniformFrameExistence :=
  have specializeParams4 := l.substitutionLaws
  have gi := l.goodReduction2 specializeParams4
  have hLift := l.liftCriterion specializeParams4 (l.minor2 specializeParams4) l.lift
  have sl := l.action3 specializeParams4
  have co := l.core hm l.elimination2 specializeParams4 gi l.latticeInput l.bounded_images_form_sublattice (l.positive specializeParams4 l.gramEstimates) (l.energyInvariance specializeParams4)
    (l.coefficientMinorBound l.gramEstimates) (l.chartEnergyBound l.elimination2 specializeParams4 l.gramEstimates (l.derivativeGrowth specializeParams4 l.flow))
    (l.eliminationInput l.elimination2 specializeParams4) x.preservingFields x.companionInput
  l.integral_log_tensor_expansion specializeParams4 l.latticeInput sl (l.base specializeParams4 l.latticeInput hLift sl) (l.radiusInput (l.desc l.latticeInput)) x.valuationResult
    (l.coefficientDerivativeMatrix l.elimination2 specializeParams4 gi l.latticeInput co) (l.partialDiagonalSum l.elimination2 specializeParams4 gi hLift sl x.first_component)

theorem cases_of_input_bound (hm : ExistsInvariantFormMetric) (l : FrameImplications) (x : ValuationLogChartInputs) :
    SIntegralOrbitFiniteness ∧ SIntegralFormHeightBound ∧ IntegerFormCoefficientBound ∧ Szpiro2 ∧ EquivalentFormFiniteness :=
  have specializeParams4 := l.substitutionLaws
  have gi := l.goodReduction2 specializeParams4
  have ge := l.interp (l.heightDerivation l.elimination2 specializeParams4 gi (uniform_frame_exists hm l x) x.frameHeightBound l.sizeHeightComparison
    (l.specialize4 specializeParams4 l.patchState l.sizeHeightComparison l.specialized_root_bound))
  have ta := l.base_bound l.elimination2 specializeParams4 l.heightInput
  have hSymp := l.decomposition2 specializeParams4 l.heightInput l.sizeHeightComparison ta (l.substitutionBounds specializeParams4) (l.complexSubstBounds specializeParams4)
    (l.sectionFamily_exists l.heightInput (l.dualBasis l.reduced) (l.traceDual l.heightInput) l.basisInput) l.localInput ge
  have sz := l.importedHypersurfaceSzpiroProof l.elimination2 specializeParams4 gi l.heightInput l.sizeHeightComparison l.glue hSymp
  ⟨l.finiteness specializeParams4 l.heightInput ta (l.substitutionBounds specializeParams4) l.transferCert hSymp, l.first_effective_condition specializeParams4 l.heightInput l.sizeHeightComparison hSymp,
    l.second_effective_condition specializeParams4 l.heightInput ta (l.substitutionBounds specializeParams4) (l.complexSubstBounds specializeParams4) l.reduced hSymp, sz, l.second_companion sz⟩

end SmoothHypersurfaces2
