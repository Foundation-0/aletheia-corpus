/- Reading edition
Organizes implications between ideal, form, frame and valuation-model laws into
structures, derives the bundled laws from them, and combines a chart cover with height
input to bound smooth reductions.
-/

import P.Varieties.V.ValuationModelsOfProjectiveForms
import P.Hypersurfaces.U.UniformFrameAndHeightAssembly

namespace ProjectiveVarieties2

structure EquationLawImplications : Prop where
  hEquationLaws : SaturationLaws
  hEvaluationLaws : GeneratorLaws
  hDerivativeLaws : FieldExtensionLaws
  hSubstitutionStep : SmoothHypersurfaces2.SubstitutionLaws → MoveLaws
  hEquationTransfer : SmoothHypersurfaces2.SubstitutionLaws → SaturationLaws → MoveLaws → CanonicalMoveTransfer
  hSmooth9 : SmoothHypersurfaces2.SubstitutionLaws → GeneratorLaws → MoveLaws → SmoothMoveInvariance
  cramer : JacobianDerivationLaws
  spanningFamily : LocalAlgebraicityStatement
  hCramerAux : LocalAlgebraicityStatement → LocalPrimeComponent
  radical : SaturationLaws → GeneratorLaws → FieldExtensionLaws → LocalPrimeComponent → NullstellensatzSaturation
  saturation6 : SaturationLaws → GeneratorLaws → FieldExtensionLaws → JacobianDerivationLaws → LocalAlgebraicityStatement → CompleteIntersectionCriterion
  hEvaluationTransfer : GeneratorLaws → JacobianDerivationLaws → CanonicalCriterion
  hSolutions : SaturationLaws → GeneratorLaws → ProjectiveNullstellensatz
  solutions : GeneratorLaws → GenericSyzygyBasis
  free : GeneratorLaws → GridBoundary
  generatorForms : GeneratorLaws → LinearFormNonZeroDivisor
  hRegularityAux : RegularityCriterion
  reg : GeneratorLaws → GridBoundary → LinearFormNonZeroDivisor → RegularityCriterion → weightedSimplex
  hRegularityTransfer : GeneratorLaws → NullstellensatzSaturation → CompleteIntersectionCriterion → ProjectiveNullstellensatz → GenericSyzygyBasis → weightedSimplex → GenericLciLift
  hGluingAux : SaturationLaws → GeneratorLaws → JacobianDerivationLaws → NullstellensatzSaturation → CanonicalCriterion → ProjectiveNullstellensatz → GenericSyzygyBasis → weightedSimplex → GenericLciLift → GenericSmoothLift
  hNiceAux : SaturationLaws → GeneratorLaws → FieldExtensionLaws → NullstellensatzSaturation → GenericSyzygyBasis → weightedSimplex → GenericSmoothLift → GenericNiceLift
  hNice : SmoothHypersurfaces2.SubstitutionLaws → SaturationLaws → GeneratorLaws → FieldExtensionLaws → MoveLaws → CanonicalMoveTransfer → SmoothMoveInvariance → NiceInvariance
  hLocalModel : SaturationLaws → GeneratorLaws → JacobianDerivationLaws → CanonicalCriterion → SmoothSpreadsOut
  hLocalTransfer : GeneratorLaws → NondegenerateSpreadsOut
  auxiliaryFact : SaturationLaws → GeneratorLaws → GenericSyzygyBasis → weightedSimplex → IndependenceSpreads
  hChartAux4 : SaturationLaws → GeneratorLaws → CompleteIntersectionCriterion → NiceGeneratorsOfIdeal
  chart2 : ComplexChart
  divides : LocalAlgebraicityStatement → ComplexChart → AnalyticToAlgebraicDivision
  buildTransferData : GeneratorLaws → LocalPrimeComponent → AnalyticToAlgebraicDivision → PolynomialGrowthRationality → LocalRationalityOnCone
  applyIntegralityTransfer : GeneratorLaws → NullstellensatzSaturation → LocalRationalityOnCone → AnalyticFieldGivesTransfer

structure EquationLaws : Prop where
  subst : SmoothHypersurfaces2.SubstitutionLaws
  sat : SaturationLaws
  gen : GeneratorLaws
  field : FieldExtensionLaws
  move : MoveLaws
  hEquationTransfer : CanonicalMoveTransfer
  smooth : SmoothMoveInvariance
  hCramerAux : LocalPrimeComponent
  radical : NullstellensatzSaturation
  hSolutions : ProjectiveNullstellensatz
  hNiceAux : GenericNiceLift
  nice : NiceInvariance
  hLocalModel : SmoothSpreadsOut
  hLocalTransfer : NondegenerateSpreadsOut
  auxiliaryFact : IndependenceSpreads
  hChartAux4 : NiceGeneratorsOfIdeal

structure FormLaws : Prop extends EquationLaws where
  linearSubst4 : ActionLaws
  components3 : SlicePolynomialLaws
  determinantForm : DeterminantFormLaws

structure FrameImplications : Prop where
  core3 : ActionLaws
  baseData6 : SlicePolynomialLaws
  auxiliaryData3 : DeterminantFormLaws
  elimination2 : FormLaws → EliminationExists
  tangentInput : FormLaws → DeterminantRepresentation
  leftInput : FormLaws → GoodReductionGLInvariant
  rightInput : FormLaws → NiceFormGenericDescent
  combineInputs : FormLaws → GoodReductionGLInvariant → NiceFormGenericDescent → NiceFormInvariance
  tangent : FormLaws → DeterminantRepresentation → DerivationIsMatrixAction
  liftCriterion : ActionLaws → SmoothHypersurfaces2.Lift → NormalizedFrameExists
  action3 : ActionLaws → FrameDerivationRigidity
  base : FormLaws → SmoothHypersurfaces2.DerivationCriteria → NormalizedFrameExists → FrameDerivationRigidity → Base
  partialDiagonalSum : FormLaws → EliminationExists → GoodReductionGLInvariant → NormalizedFrameExists → FrameDerivationRigidity → SmoothHypersurfaces2.ValuationCompactness → FiniteLogReductionCharts
  radiusFlowReduction : SmoothHypersurfaces2.PolynomialRadiusDerivationFlow → AnalyticArcThroughPoint
  formLaws : FormLaws → DerivativeOfSpecialization
  diskBound2 : SmoothHypersurfaces2.OperatorModel.SchwarzDiskBound → DiskBoundFromMetric
  positive : SmoothHypersurfaces2.GramDeterminantEstimates → DerivativeOfSpecialization → EnergyConditionOfTransversality
  energyInvariance : FormLaws → AnalyticArcThroughPoint → DerivativeOfSpecialization → EnergySubstitutionInvariance
  coefficientMinorBound : FormLaws → SmoothHypersurfaces2.GramDeterminantEstimates → AnalyticArcThroughPoint → DerivativeOfSpecialization → EnergyCoefficientMinorBound
  derivativeGrowth : SmoothHypersurfaces2.PolynomialRadiusDerivationFlow → DerivativeOfSpecialization → DiskBoundFromMetric → NormalizedDerivativeGrowthBound
  chartEnergyBound : FormLaws → SmoothHypersurfaces2.GramDeterminantEstimates → NormalizedDerivativeGrowthBound → ChartEnergyDeterminantBound
  core : FormLaws → EliminationExists → SmoothHypersurfaces2.DerivationCriteria → SmoothHypersurfaces2.ExistsDerivationStableFiniteModel → EnergyConditionOfTransversality → EnergySubstitutionInvariance → EnergyCoefficientMinorBound → ChartEnergyDeterminantBound → SmoothHypersurfaces2.FiniteLogDerivationChartCover →
    SimultaneousValuationBound → Core
  coefficientDerivativeMatrix : FormLaws → EliminationExists → SmoothHypersurfaces2.DerivationCriteria → Core → RelativeDerivativeDeterminantBounds
  integral_log_tensor_expansion : FormLaws → SmoothHypersurfaces2.DerivationCriteria → FrameDerivationRigidity → Base → SmoothHypersurfaces2.FrameOfAlgebraicClosure → SmoothHypersurfaces2.LogDerivativeExpansion → RelativeDerivativeDeterminantBounds → FiniteLogReductionCharts → UniformFrameExistence
  specialize4 : ActionLaws → SmoothHypersurfaces2.BoundedDegreeSpecializationLifts → SmoothHypersurfaces2.SizeHeightComparison → SmoothHypersurfaces2.SpecializedRootSizeBound → TransformedCoefficientSizeTransfer
  exists_finite_prime_cover : GenericToUniformConstant
  interp : FormLaws → EliminationExists → UniformFrameExistence → SmoothHypersurfaces2.LogFrameSpecializationHeightBound → SmoothHypersurfaces2.SizeHeightComparison → TransformedCoefficientSizeTransfer → GenericToUniformConstant → UniformBoundStatement4
  canonicalClassFromInputs : FormLaws → NiceFormInvariance → NiceFormGenericDescent → DerivationIsMatrixAction → AnalyticArcThroughPoint → DerivativeOfSpecialization → AnalyticFieldGivesTransfer → SmoothCanonicalClassExists

structure ValuationModelImplications : Prop where
  derivationBase : ValLaws
  pointData2 : EquationLaws → FlatImpliesReduction
  derivationData : EquationLaws → LciImpliesReduction
  derive : DerivationExtensionCriterion
  equationLaws : EquationLaws → PrimeIdealOfGenericPoint
  constant : EquationLaws → RatioConstantCriterion
  ratio : EquationLaws → ValLaws → RatioConstantCriterion → CanonicalRatioExists
  baseReduction : ValLaws → FrameOverValuationRing
  deriveConclusion : EquationLaws → ValLaws → DerivationExtensionCriterion → PrimeIdealOfGenericPoint → FrameOverValuationRing → RatioValuationBound2
  sep : EquationLaws → ValLaws → FlatImpliesReduction → CanonicalRatioExists → RatioValuationBound2 → ScaledIntegralTransformExists
  closure : FieldExtensionLaws → IdealBaseChangeCompat
  pointCriterion : FormLaws → FlatImpliesReduction → IdealBaseChangeCompat → GoodModelLaws
  separationCriterion : FormLaws → ScaledIntegralTransformExists → IdealBaseChangeCompat → GoodModelLaws → GoodModelRigidity
  generators9 : ActionLaws → NilpotentStabilizerTrivial
  stabilizer3 : ActionLaws → DiagonalActionInjective
  stabilizer4 : ActionLaws → StabilizerJordanDecomposition
  diagonal_equalizer_stable : FormLaws → GoodModelLaws → GoodModelRigidity → NilpotentStabilizerTrivial → DiagonalActionInjective → StabilizerJordanDecomposition → Stab
  stabilizerInput : FormLaws → DeterminantRepresentation → IntegralSpanCharacterization
  stabilizerReduction : FormLaws → Stab → IntegralSpanCharacterization → ModelGivesSmoothReduction
  stabilizerProperty : FormLaws → Stab → IdealFromAlternatingForm
  rootSizeReduction : ActionLaws → SmoothHypersurfaces2.DerivationCriteria → SmoothHypersurfaces2.SpecializedRootSizeBound → GenericToUniformConstant → BoundedStabilizingMatrix
  eq_one_of_inertia_finite_order : FormLaws → SmoothHypersurfaces2.ValuationIntegralityCriteria → NiceFormGenericDescent → LciImpliesReduction → GenericToUniformConstant → ShiftChainCondition
  reductionLemma2 : ActionLaws → SmoothHypersurfaces2.ValuationIntegralityCriteria → FoundationalBounds
  decomposition2 : FormLaws → SmoothHypersurfaces2.ValuationIntegralityCriteria → SmoothHypersurfaces2.SizeHeightComparison → SmoothHypersurfaces2.QuantitativeMatrixDescent → SmoothHypersurfaces2.BoundedGaloisExtensionDegree → NiceFormInvariance → GoodModelLaws → GoodModelRigidity → ModelGivesSmoothReduction →
    BoundedStabilizingMatrix → ShiftChainCondition → FoundationalBounds → ∀ a b, 0 < a → SmoothReductionBound a b → IntegralCoefficientBound a b
  global : FormLaws → SmoothHypersurfaces2.ValuationIntegralityCriteria → SmoothHypersurfaces2.SizeHeightComparison → SmoothHypersurfaces2.BoundedMatrixApproximation → NiceFormInvariance → GoodModelLaws → GoodModelRigidity → ShiftChainCondition → FoundationalBounds → GlobalGoodModelExists
  importedHypersurfaceSzpiroProof : FormLaws → SmoothHypersurfaces2.SizeHeightComparison → NiceFormInvariance → IdealFromAlternatingForm → GlobalGoodModelExists → ∀ a b, 0 < a → IntegralCoefficientBound a b → Szpiro2 a b
  second_companion : ∀ a b, Szpiro2 a b → EquivalentFormFiniteness a b

theorem equationLaws_of_implications (f : SmoothHypersurfaces2.FrameImplications) (l : EquationLawImplications) : EquationLaws :=
  have hLiftData := f.substitutionLaws
  have mv := l.hSubstitutionStep hLiftData
  have equationData := l.hEquationTransfer hLiftData l.hEquationLaws mv
  have evalData := l.hSmooth9 hLiftData l.hEvaluationLaws mv
  have lp := l.hCramerAux l.spanningFamily
  have radicalData := l.radical l.hEquationLaws l.hEvaluationLaws l.hDerivativeLaws lp
  have ge := l.saturation6 l.hEquationLaws l.hEvaluationLaws l.hDerivativeLaws l.cramer l.spanningFamily
  have ci := l.hEvaluationTransfer l.hEvaluationLaws l.cramer
  have nz := l.hSolutions l.hEquationLaws l.hEvaluationLaws
  have solutionsData := l.solutions l.hEvaluationLaws
  have regularData := l.reg l.hEvaluationLaws (l.free l.hEvaluationLaws) (l.generatorForms l.hEvaluationLaws) l.hRegularityAux
  have finalData := l.hGluingAux l.hEquationLaws l.hEvaluationLaws l.cramer radicalData ci nz solutionsData regularData (l.hRegularityTransfer l.hEvaluationLaws radicalData ge nz solutionsData regularData)
  ⟨hLiftData, l.hEquationLaws, l.hEvaluationLaws, l.hDerivativeLaws, mv, equationData, evalData, lp, radicalData, nz,
    l.hNiceAux l.hEquationLaws l.hEvaluationLaws l.hDerivativeLaws radicalData solutionsData regularData finalData,
    l.hNice hLiftData l.hEquationLaws l.hEvaluationLaws l.hDerivativeLaws mv equationData evalData, l.hLocalModel l.hEquationLaws l.hEvaluationLaws l.cramer ci,
    l.hLocalTransfer l.hEvaluationLaws, l.auxiliaryFact l.hEquationLaws l.hEvaluationLaws solutionsData regularData, l.hChartAux4 l.hEquationLaws l.hEvaluationLaws ge⟩

theorem formLaws_of_implications (f : SmoothHypersurfaces2.FrameImplications) (l : EquationLawImplications) (m : FrameImplications) : FormLaws :=
  ⟨equationLaws_of_implications f l, m.core3, m.baseData6, m.auxiliaryData3⟩

theorem uniform_frame_exists (f : SmoothHypersurfaces2.FrameImplications) (x : SmoothHypersurfaces2.ValuationLogChartInputs) (diskBound3 : SmoothHypersurfaces2.OperatorModel.SchwarzDiskBound) (diskBound : SimultaneousValuationBound) (l : EquationLawImplications)
    (m : FrameImplications) : UniformFrameExistence :=
  have k := formLaws_of_implications f l m
  have el := m.elimination2 k
  have liftStep := m.formLaws k
  have hLiftCriterion := m.liftCriterion k.linearSubst4 f.lift
  have sl := m.action3 k.linearSubst4
  have co := m.core k el f.latticeInput f.bounded_images_form_sublattice (m.positive f.gramEstimates liftStep) (m.energyInvariance k (m.radiusFlowReduction f.flow) liftStep)
    (m.coefficientMinorBound k f.gramEstimates (m.radiusFlowReduction f.flow) liftStep) (m.chartEnergyBound k f.gramEstimates (m.derivativeGrowth f.flow liftStep (m.diskBound2 diskBound3)))
    x.preservingFields diskBound
  m.integral_log_tensor_expansion k f.latticeInput sl (m.base k f.latticeInput hLiftCriterion sl) (f.radiusInput (f.desc f.latticeInput)) x.valuationResult
    (m.coefficientDerivativeMatrix k el f.latticeInput co) (m.partialDiagonalSum k el (m.leftInput k) hLiftCriterion sl x.first_component)

theorem geometric_point_statement (f : SmoothHypersurfaces2.FrameImplications) (x : SmoothHypersurfaces2.ValuationLogChartInputs) (diskBound3 : SmoothHypersurfaces2.OperatorModel.SchwarzDiskBound) (diskBound : SimultaneousValuationBound) (l : EquationLawImplications)
    (m : FrameImplications) : UniformBoundStatement4 :=
  have k := formLaws_of_implications f l m
  m.interp k (m.elimination2 k) (uniform_frame_exists f x diskBound3 diskBound l m) x.frameHeightBound f.sizeHeightComparison
    (m.specialize4 k.linearSubst4 f.patchState f.sizeHeightComparison f.specialized_root_bound) m.exists_finite_prime_cover

theorem chart_cover_of_implications (f : SmoothHypersurfaces2.FrameImplications) (hGrowthRational : PolynomialGrowthRationality) (l : EquationLawImplications) (m : FrameImplications) : SmoothCanonicalClassExists :=
  have k := formLaws_of_implications f l m
  m.canonicalClassFromInputs k (m.combineInputs k (m.leftInput k) (m.rightInput k)) (m.rightInput k) (m.tangent k (m.tangentInput k)) (m.radiusFlowReduction f.flow)
    (m.formLaws k) (l.applyIntegralityTransfer k.gen k.radical (l.buildTransferData k.gen k.hCramerAux (l.divides l.spanningFamily l.chart2) hGrowthRational))

theorem smooth_reduction_bound_of_cover {a b : ℕ} (hm : ExistsInvariantFormMetric a b) (cl : SmoothCanonicalClassExists) (ge : UniformBoundStatement4) : SmoothReductionBound a b := by
  intro s N n d r
  obtain ⟨c, θ, hGrowthRational, tor⟩ := hm N n d (multiDegreeIndex s N d)
  obtain ⟨𝒞, h⟩ := cl s N n d a b θ tor
  obtain ⟨c', hc⟩ := ge s N n d a b c θ 𝒞 hGrowthRational r
  exact ⟨c', fun K _ _ hr M F h0 hF => hc K hr M F h0 ((h K F).2 hF)⟩

theorem cases_of_input_bound {a b : ℕ} (ha : 0 < a) (ge : SmoothReductionBound a b) (f : SmoothHypersurfaces2.FrameImplications) (l : EquationLawImplications) (m : FrameImplications) (t : ValuationModelImplications) :
    EquivalentFormFiniteness a b ∧ Szpiro2 a b :=
  have k := formLaws_of_implications f l m
  have towerData := k.toEquationLaws
  have stepData := m.combineInputs k (m.leftInput k) (m.rightInput k)
  have mm := t.pointData2 towerData
  have cl := t.closure k.field
  have fl := t.pointCriterion k mm cl
  have sf := t.separationCriterion k (t.sep towerData t.derivationBase mm (t.ratio towerData t.derivationBase (t.constant towerData))
    (t.deriveConclusion towerData t.derivationBase t.derive (t.equationLaws towerData) (t.baseReduction t.derivationBase))) cl fl
  have st := t.diagonal_equalizer_stable k fl sf (t.generators9 k.linearSubst4) (t.stabilizer3 k.linearSubst4) (t.stabilizer4 k.linearSubst4)
  have ta := t.eq_one_of_inertia_finite_order k f.heightInput (m.rightInput k) (t.derivationData towerData) m.exists_finite_prime_cover
  have sz := t.reductionLemma2 k.linearSubst4 f.heightInput
  have towerBound := t.decomposition2 k f.heightInput f.sizeHeightComparison
    (f.sectionFamily_exists f.heightInput (f.dualBasis f.reduced) (f.traceDual f.heightInput) f.basisInput) f.localInput stepData fl sf
    (t.stabilizerReduction k st (t.stabilizerInput k (m.tangentInput k))) (t.rootSizeReduction k.linearSubst4 f.latticeInput f.specialized_root_bound m.exists_finite_prime_cover) ta sz a b ha ge
  have h := t.importedHypersurfaceSzpiroProof k f.sizeHeightComparison stepData (t.stabilizerProperty k st) (t.global k f.heightInput f.sizeHeightComparison f.glue stepData fl sf ta sz) a b ha towerBound
  ⟨t.second_companion a b h, h⟩

theorem main_bounds_of_form_metric {a b : ℕ} (ha : 0 < a) (hm : ExistsInvariantFormMetric a b) (f : SmoothHypersurfaces2.FrameImplications) (x : SmoothHypersurfaces2.ValuationLogChartInputs) (diskBound3 : SmoothHypersurfaces2.OperatorModel.SchwarzDiskBound)
    (diskBound : SimultaneousValuationBound) (hGrowthRational : PolynomialGrowthRationality) (l : EquationLawImplications) (m : FrameImplications) (t : ValuationModelImplications) :
    EquivalentFormFiniteness a b ∧ Szpiro2 a b :=
  cases_of_input_bound ha (smooth_reduction_bound_of_cover hm (chart_cover_of_implications f hGrowthRational l m) (geometric_point_statement f x diskBound3 diskBound l m)) f l m t

end ProjectiveVarieties2
