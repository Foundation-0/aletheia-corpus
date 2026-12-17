/- Reading edition
Bundles the many component statements into a single directions structure, packages uniform
bound inputs and effective formula ingredients, and assembles them into log tensor
existence and a common condition.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.F.FramedPointsAndIntegrality
import P.Varieties.S.SpecializationHeightAndModelBounds

namespace ProjectiveVarieties2

structure DirectionsIncluded : Prop extends FormLaws where
  cramer : JacobianDerivationLaws
  spanningFamily : LocalAlgebraicityStatement
  saturation6 : CompleteIntersectionCriterion
  hEvaluationTransfer : CanonicalCriterion
  solutions : GenericSyzygyBasis
  reg : weightedSimplex
  elimination2 : EliminationExists
  tangentInput : DeterminantRepresentation
  leftInput : GoodReductionGLInvariant
  rightInput : NiceFormGenericDescent
  combineInputs : NiceFormInvariance
  tangent : DerivationIsMatrixAction
  action3 : FrameDerivationRigidity
  base : Base
  partialDiagonalSum : FiniteLogReductionCharts
  radiusFlowReduction : AnalyticArcThroughPoint
  formLaws : DerivativeOfSpecialization
  diskBound2 : DiskBoundFromMetric
  specialize4 : TransformedCoefficientSizeTransfer
  exists_finite_prime_cover : GenericToUniformConstant
  derivationBase : ValLaws
  pointData2 : FlatImpliesReduction
  derivationData : LciImpliesReduction
  derive : DerivationExtensionCriterion
  ratio : CanonicalRatioExists
  baseReduction : FrameOverValuationRing
  closure : IdealBaseChangeCompat
  pointCriterion : GoodModelLaws
  separationCriterion : GoodModelRigidity
  stabilizerReduction : ModelGivesSmoothReduction
  stabilizerProperty : IdealFromAlternatingForm
  rootSizeReduction : BoundedStabilizingMatrix
  eq_one_of_inertia_finite_order : ShiftChainCondition
  reductionLemma2 : FoundationalBounds
  global : GlobalGoodModelExists
  companionInput : SimultaneousValuationBound
  latticeInput : SmoothHypersurfaces2.DerivationCriteria
  bounded_images_form_sublattice : SmoothHypersurfaces2.ExistsDerivationStableFiniteModel
  flow : SmoothHypersurfaces2.PolynomialRadiusDerivationFlow
  gramEstimates : SmoothHypersurfaces2.GramDeterminantEstimates
  first_component : SmoothHypersurfaces2.ValuationCompactness
  valuationResult : SmoothHypersurfaces2.LogDerivativeExpansion
  preservingFields : SmoothHypersurfaces2.FiniteLogDerivationChartCover
  patchState : SmoothHypersurfaces2.BoundedDegreeSpecializationLifts
  heightInput : SmoothHypersurfaces2.ValuationIntegralityCriteria
  sizeHeightComparison : SmoothHypersurfaces2.SizeHeightComparison
  specialized_root_bound : SmoothHypersurfaces2.SpecializedRootSizeBound
  dualBasis : SmoothHypersurfaces2.TraceControlledMatrixSelection
  sectionFamily_exists : SmoothHypersurfaces2.QuantitativeMatrixDescent
  localInput : SmoothHypersurfaces2.BoundedGaloisExtensionDegree

structure UniformBoundInputs : Prop where
  left_supplement_of_base : UniformBounds2.DualDerivationsAndJacobianChange
  valuation_div_eq_one_iff : UniformBounds2.jacobianBoundOrAdaptedBasis
  dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties
  hOrderBound9 : UniformBounds2.localJacobianBoundProperties
  rel : UniformBounds2.BoundedSeminormKernelGenerators
  hundred_le_lam : UniformBounds2.boundedCommonFieldExtension
  toTensor2 : UniformBounds2.BaseChangeProperties2
  pow : UniformBounds2.GenericCompositumExists
  exists_finite_integrality_test : UniformBounds2.jacobianBoundAtAllValuations
  normalize4 : UniformBounds2.ProductEmbeddingStructure
  commutator3 : UniformBounds2.ExistsGrowthProductSection

structure FoundationalImplications : Prop where
  rings : DirectionsIncluded → StableAlgebraLocalization
  baseData4 : DirectionsIncluded → SmoothImpliesNormal
  mem_range_of_mem_all_dvr : DirectionsIncluded → DvrIntersectionCriterion
  directionsData : DirectionsIncluded → AffineChartSmooth
  localData4 : DirectionsIncluded → SmoothChartsGiveEquations
  eq_zero_of_bounded_coefficients : DirectionsIncluded → SaturationDescends
  directionsBound : DirectionsIncluded → TensorChartChangeLaw
  patchData : DirectionsIncluded → LocalChartUnitExists
  patches : DirectionsIncluded → SmoothImpliesNormal → SmoothChartsGiveEquations → TensorChartChangeLaw → LocalChartUnitExists → SmoothChartCoverExists → LogChartPatchExists
  directionData : DirectionsIncluded → SaturationDescends → ModelIsLogChart
  directionBounds : DirectionsIncluded → SaturationDescends → ModelTripleFormNonvanishing
  directionCompatibility : DirectionsIncluded → SaturationDescends → ModelSpherePointwiseBound
  slot_optional_label_card_le : DirectionsIncluded → ValuationContainmentBound
  tsum_lintegral_jacobian_sq_le_mul_volume : DirectionsIncluded → AreaFormulaBound
  null : DirectionsIncluded → IsNegligible
  kernelData : DirectionsIncluded → ValuationContainmentBound → FiniteFiberJacobianTransfer
  jacobianData : DirectionsIncluded → AreaFormulaBound → IsNegligible → FiniteFiberJacobianTransfer → TranscendentalJacobianIntegralBound
  jacobianCompatibility : DirectionsIncluded → SaturationDescends → TranscendentalJacobianIntegralBound → ModelIntegralBound
  irred : DirectionsIncluded → UniformBoundInputs → Irred2
  uniformBound4 : DirectionsIncluded → UniformBoundInputs → LocalChartUnitExists → ExistsGenericFrame
  irredInput : DirectionsIncluded → UniformBoundInputs → ModelPointFirstCompanion
  patchCompatibility : DirectionsIncluded → UniformBoundInputs → TensorChartChangeLaw → LocalChartUnitExists → PointHeightBoundsAndGeneralType
  patchAux : DirectionsIncluded → UniformBoundInputs → IntegralClosureFinite
  holomorphicInput : DirectionsIncluded → UniformBoundInputs → IntegralClosureFinite → DerivationPreservesIntegrality
  holomorphic : DirectionsIncluded → UniformBoundInputs → DvrIntersectionCriterion → IntegralClosureFinite → DerivationPreservesIntegrality → DerivationTagIntegrality
  integral : DirectionsIncluded → UniformBoundInputs → TensorChartChangeLaw → LocalChartUnitExists → DerivationTagIntegrality → Integral
  integralCompatibility : DirectionsIncluded → UniformBoundInputs → SmoothImpliesNormal → AffineChartSmooth → Integral → SectionsRealizePolynomials
  derivation_eq_zero_of_coeff : DirectionsIncluded → UniformBoundInputs → TensorChartChangeLaw → PointHeightBoundsAndGeneralType → SectionsRealizePolynomials → DerivativeTransferCriterion
  boundInputs : DirectionsIncluded → UniformBoundInputs → SimultaneousExtensionExists
  shiftData3 : DirectionsIncluded → UniformBoundInputs → FrameTransportUnderExtension
  heightBound20 : DirectionsIncluded → UniformBoundInputs → DerivativeTransferCriterion → SimultaneousExtensionExists → FrameTransportUnderExtension → FramedPointsDescend
  heightDomination : DirectionsIncluded → UniformBoundInputs → AlgebraicHeightDomination
  product : DirectionsIncluded → UniformBoundInputs → AlgebraicHeightDomination → AlgebraicTaggedBound
  root : DirectionsIncluded → UniformBoundInputs → HasBoundedImplicitDerivative
  hRelation39 : DirectionsIncluded → UniformBoundInputs → Irred2 → ExistsGenericFrame → ModelPointFirstCompanion → PointHeightBoundsAndGeneralType → Integral → FramedPointsDescend → AlgebraicTaggedBound → HasBoundedImplicitDerivative → ChartDataExists
  comparisonData2 : DirectionsIncluded → LocalAnalyticChartExists
  directionsCover : DirectionsIncluded → chartNonvanishingDensity → chartDerivativeAndLocalization
  directionInput : DirectionsIncluded → chartNonvanishingDensity
  period_representation_bounds : DirectionsIncluded → HolomorphicSpecialization
  comparison3 : DirectionsIncluded → LocalAnalyticChartExists → chartDerivativeAndLocalization → HolomorphicSpecialization → eliminationWeightedIterateBound
  connectionData : DirectionsIncluded → HolomorphicSpecialization → logChartDirectionalBound
  connected : DirectionsIncluded → IrreducibilityStatement
  bounded : DirectionsIncluded → LocalAnalyticChartExists → chartDerivativeAndLocalization → HolomorphicSpecialization → IrreducibilityStatement → meanValueBoundOffHypersurface → Bounded2
  locally_constant_of_closed_fibers : DirectionsIncluded → LocalAnalyticChartExists → chartNonvanishingDensity → weightedAnalyticRationality → chartLocallyConstantIsConstant
  line : DirectionsIncluded → LocalAnalyticChartExists → chartDerivativeAndLocalization → chartNonvanishingDensity → HolomorphicSpecialization → weightedAnalyticRationality → UniformBoundConjecture
  indexData : DirectionsIncluded → HolomorphicSpecialization → unitGramWeightedCondition
  mainInput : DirectionsIncluded → LocalAnalyticChartExists → chartDerivativeAndLocalization → HolomorphicSpecialization → iterateBoundOfDirectionalBound
  directionsFrames : DirectionsIncluded → eliminationWeightedIterateBound → DerivativeCoefficientBound
  projectiveInput : DirectionsIncluded → iteratedMapBaseChange
  boundedConstruction : DirectionsIncluded → ExistsIteratedDerivativeModel → ChartDataExists → StableAlgebraLocalization → LogChartPatchExists → ModelIsLogChart → ModelTripleFormNonvanishing → ModelSpherePointwiseBound → ModelIntegralBound → chartDerivativeAndLocalization → eliminationWeightedIterateBound → Bounded2 → existsBoundedIteratedMapModel
  projectiveConstruction : DirectionsIncluded → StableAlgebraLocalization → HolomorphicSpecialization → chartLocallyConstantIsConstant → UniformBoundConjecture → unitGramWeightedCondition → iteratedMapBaseChange → complexIntegralTensorExistence
  complexifyPolynomial : DirectionsIncluded → complexDifferentialFieldExtension
  shiftInput : DirectionsIncluded → complexDifferentialFieldExtension → iteratedMapBaseChange → complexIntegralTensorExistence → algClosedIntegralTensorExistence
  assembly : DirectionsIncluded → LogDerivativeUnitCover → existsBoundedIteratedMapModel → logChartDirectionalBound → iterateBoundOfDirectionalBound → DerivativeCoefficientBound → algClosedIntegralTensorExistence → tensorInLogAndCoefficientFrames
  initialReduction : DirectionsIncluded → tensorInLogAndCoefficientFrames → tensorInDifferentialFrames
  reductionData : DirectionsIncluded → logTensorDescent
  combineReduction : DirectionsIncluded → tensorInDifferentialFrames → logTensorDescent → logTensorOfPotentialGoodReduction
  projective_ideal_log_tensor_existence_holds : DirectionsIncluded → logTensorOfPotentialGoodReduction → projectiveIdealLogTensorExistence
  directionsPresent : DirectionsIncluded → ValuationContainmentBound → UniformIntegralityWitness
  present : DirectionsIncluded → HeightBoundedSpecialization
  reductionCompatibility : DirectionsIncluded → logTensorOfPotentialGoodReduction → SpecializationRatioHeightBound → GoodReductionBoundedModel
  sectionData : DirectionsIncluded → GoodModelControlledApprox
  integrality5 : DirectionsIncluded → ControlledMoveIntegrality
  defectInput : DirectionsIncluded → ControlledApproxDenominatorBound
  reduction10 : DirectionsIncluded → GoodModelControlledApprox → ControlledMoveIntegrality → ControlledApproxDenominatorBound → BoundedConjugatorDenominator
  auxiliaryData2 : DirectionsIncluded → SmallIdealGeneratorsAndResidues
  deriveAuxiliary : DirectionsIncluded → SmallIdealGeneratorsAndResidues → ConjugatorDenominatorClearing
  reductionInput : DirectionsIncluded → BoundedConjugateCoefficients
  reduce : DirectionsIncluded → BoundedConjugatorDenominator → ConjugatorDenominatorClearing → BoundedConjugateCoefficients → ScaledIntegralConjugatorExists
  positivity2 : DirectionsIncluded → GoodReductionBoundedModel → ScaledIntegralConjugatorExists → ∀ a b, 0 < a → 0 < b → IntegralCoefficientBound a b

theorem directions_included_of_inputs (f : SmoothHypersurfaces2.FrameImplications) (x : SmoothHypersurfaces2.ValuationLogChartInputs) (diskBound3 : SmoothHypersurfaces2.OperatorModel.SchwarzDiskBound) (diskBound : SimultaneousValuationBound) (l : EquationLawImplications) (m : FrameImplications)
    (t : ValuationModelImplications) : DirectionsIncluded :=
  have k := formLaws_of_implications f l m
  have hTower := k.toEquationLaws
  have gg := m.rightInput k
  have hMAux := m.combineInputs k (m.leftInput k) gg
  have hLiftCriterion := m.liftCriterion k.linearSubst4 f.lift
  have sl := m.action3 k.linearSubst4
  have mm := t.pointData2 hTower
  have cl := t.closure k.field
  have fl := t.pointCriterion k mm cl
  have hRatio := t.ratio hTower t.derivationBase (t.constant hTower)
  have sf := t.separationCriterion k (t.sep hTower t.derivationBase mm hRatio
    (t.deriveConclusion hTower t.derivationBase t.derive (t.equationLaws hTower) (t.baseReduction t.derivationBase))) cl fl
  have st := t.diagonal_equalizer_stable k fl sf (t.generators9 k.linearSubst4) (t.stabilizer3 k.linearSubst4) (t.stabilizer4 k.linearSubst4)
  have ta := t.eq_one_of_inertia_finite_order k f.heightInput gg (t.derivationData hTower) m.exists_finite_prime_cover
  have sz := t.reductionLemma2 k.linearSubst4 f.heightInput
  ⟨k, l.cramer, l.spanningFamily, l.saturation6 k.sat k.gen k.field l.cramer l.spanningFamily, l.hEvaluationTransfer k.gen l.cramer, l.solutions k.gen,
    l.reg k.gen (l.free k.gen) (l.generatorForms k.gen) l.hRegularityAux, m.elimination2 k, m.tangentInput k, m.leftInput k, gg, hMAux,
    m.tangent k (m.tangentInput k), sl, m.base k f.latticeInput hLiftCriterion sl, m.partialDiagonalSum k (m.elimination2 k) (m.leftInput k) hLiftCriterion sl x.first_component,
    m.radiusFlowReduction f.flow, m.formLaws k, m.diskBound2 diskBound3, m.specialize4 k.linearSubst4 f.patchState f.sizeHeightComparison f.specialized_root_bound, m.exists_finite_prime_cover, t.derivationBase,
    mm, t.derivationData hTower, t.derive, hRatio, t.baseReduction t.derivationBase, cl, fl, sf, t.stabilizerReduction k st (t.stabilizerInput k (m.tangentInput k)),
    t.stabilizerProperty k st, t.rootSizeReduction k.linearSubst4 f.latticeInput f.specialized_root_bound m.exists_finite_prime_cover, ta, sz,
    t.global k f.heightInput f.sizeHeightComparison f.glue hMAux fl sf ta sz, diskBound, f.latticeInput, f.bounded_images_form_sublattice, f.flow, f.gramEstimates, x.first_component,
    x.valuationResult, x.preservingFields, f.patchState, f.heightInput, f.sizeHeightComparison, f.specialized_root_bound, f.dualBasis f.reduced,
    f.sectionFamily_exists f.heightInput (f.dualBasis f.reduced) (f.traceDual f.heightInput) f.basisInput, f.localInput⟩

theorem log_tensor_and_existence (o : DirectionsIncluded) (u : UniformBoundInputs) (q : FoundationalImplications) (hypothesis : ExistsIteratedDerivativeModel) (hResolved : SmoothChartCoverExists) (hNullAux : meanValueBoundOffHypersurface)
    (hDirectionComparison : weightedAnalyticRationality) (hLatticeData : LogDerivativeUnitCover) : logTensorOfPotentialGoodReduction ∧ projectiveIdealLogTensorExistence :=
  have hRings := q.rings o
  have hBaseData := q.baseData4 o
  have hFormulaInput := q.mem_range_of_mem_all_dvr o
  have hIntegralInput := q.directionsData o
  have hLocalData := q.localData4 o
  have hPullZero := q.eq_zero_of_bounded_coefficients o
  have hPatchData := q.directionsBound o
  have hPatchCover := q.patchData o
  have hPatches := q.patches o hBaseData hLocalData hPatchData hPatchCover hResolved
  have hPatchEstimate := q.directionData o hPullZero
  have hPatchControl := q.directionBounds o hPullZero
  have hPatchBound := q.directionCompatibility o hPullZero
  have hNormData := q.slot_optional_label_card_le o
  have hCases := q.tsum_lintegral_jacobian_sq_le_mul_volume o
  have hNull := q.null o
  have hLabelBound := q.kernelData o hNormData
  have hJacobian := q.jacobianData o hCases hNull hLabelBound
  have hPatchSlotBound := q.jacobianCompatibility o hPullZero hJacobian
  have hIrred8 := q.irred o u
  have hAnalyticInput8 := q.uniformBound4 o u hPatchCover
  have hAnalyticAux4 := q.irredInput o u
  have hBaseChange4 := q.patchCompatibility o u hPatchData hPatchCover
  have hHolomorphicData := q.patchAux o u
  have hHolomorphicAux := q.holomorphicInput o u hHolomorphicData
  have hThetaType := q.holomorphic o u hFormulaInput hHolomorphicData hHolomorphicAux
  have hIntegral := q.integral o u hPatchData hPatchCover hThetaType
  have hBaseChangeAux := q.integralCompatibility o u hBaseData hIntegralInput hIntegral
  have hTorsionCardEq := q.derivation_eq_zero_of_coeff o u hPatchData hBaseChange4 hBaseChangeAux
  have hAuxData := q.boundInputs o u
  have hTorsionAux := q.shiftData3 o u
  have hTorsionEstimate := q.heightBound20 o u hTorsionCardEq hAuxData hTorsionAux
  have hProductInput := q.heightDomination o u
  have hProduct := q.product o u hProductInput
  have hRoot := q.root o u
  have hFinal := q.hRelation39 o u hIrred8 hAnalyticInput8 hAnalyticAux4 hBaseChange4 hIntegral hTorsionEstimate hProduct hRoot
  have hComparisonData := q.comparisonData2 o
  have hDirectionData := q.directionsCover o (q.directionInput o)
  have hDirectionInput := q.directionInput o
  have hConnectionInput := q.period_representation_bounds o
  have hFiberData := q.comparison3 o hComparisonData hDirectionData hConnectionInput
  have hConnectionAux := q.connectionData o hConnectionInput
  have hConnected := q.connected o
  have hBounded := q.bounded o hComparisonData hDirectionData hConnectionInput hConnected hNullAux
  have hDirectionBound := q.locally_constant_of_closed_fibers o hComparisonData hDirectionInput hDirectionComparison
  have hLine := q.line o hComparisonData hDirectionData hDirectionInput hConnectionInput hDirectionComparison
  have hComponentsAux := q.indexData o hConnectionInput
  have hFiberComparison := q.mainInput o hComparisonData hDirectionData hConnectionInput
  have hFiberEstimate2 := q.directionsFrames o hFiberData
  have hInitData := q.projectiveInput o
  have hPatchEntropyBound := q.boundedConstruction o hypothesis hFinal hRings hPatches hPatchEstimate hPatchControl hPatchBound hPatchSlotBound hDirectionData hFiberData hBounded
  have hProjectiveAux := q.projectiveConstruction o hRings hConnectionInput hDirectionBound hLine hComponentsAux hInitData
  have hProjectiveData := q.complexifyPolynomial o
  have hProjectiveBound := q.shiftInput o hProjectiveData hInitData hProjectiveAux
  have hCombinedEstimate4 := q.assembly o hLatticeData hPatchEntropyBound hConnectionAux hFiberComparison hFiberEstimate2 hProjectiveBound
  have hReducedEstimate := q.initialReduction o hCombinedEstimate4
  have hFinalInput := q.reductionData o
  have hFormBound3 := q.combineReduction o hReducedEstimate hFinalInput
  have hFormConsequence := q.projective_ideal_log_tensor_existence_holds o hFormBound3
  ⟨hFormBound3, hFormConsequence⟩

theorem common_condition_of_inputs (o : DirectionsIncluded) (q : FoundationalImplications) (t : ValuationModelImplications) (hFormBound3 : logTensorOfPotentialGoodReduction) (hFormulaInput2 : SpecializationRatioHeightBound) : ComputableModelFiniteness :=
  have hFormulaBound := q.reductionCompatibility o hFormBound3 hFormulaInput2
  have hSectionData := q.sectionData o
  have hSectionCondition := q.integrality5 o
  have hMassAux3 := q.defectInput o
  have hSectionMassDefect := q.reduction10 o hSectionData hSectionCondition hMassAux3
  have hReductionData2 := q.auxiliaryData2 o
  have hReductionInput3 := q.deriveAuxiliary o hReductionData2
  have hReductionAux4 := q.reductionInput o
  have hReduce3 := q.reduce o hSectionMassDefect hReductionInput3 hReductionAux4
  have hCommonCondition2 := q.positivity2 o hFormulaBound hReduce3
  fun a b ha hb =>
    have h := t.importedHypersurfaceSzpiroProof o.toFormLaws o.sizeHeightComparison o.combineInputs o.stabilizerProperty o.global a b ha (hCommonCondition2 a b ha hb)
    ⟨t.second_companion a b h, h⟩

end ProjectiveVarieties2
