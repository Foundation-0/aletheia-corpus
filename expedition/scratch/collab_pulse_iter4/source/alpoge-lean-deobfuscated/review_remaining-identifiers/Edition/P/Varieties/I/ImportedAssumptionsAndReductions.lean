/- Reading edition
Packages imported assumptions and the chain of reduction steps as structures, then
combines them to derive control from vanishing bounds and rational frame integrality.
-/

import P.Varieties.D.DerivationFrameProgramStatements
import P.Varieties.F.FoundationalInputBundle

namespace ProjectiveVarieties2.K

structure ImportedAssumptions : Prop extends SlopeInputs2 where
  latticeInput : SmoothHypersurfaces2.DerivationCriteria
  bounded_images_form_sublattice : SmoothHypersurfaces2.ExistsDerivationStableFiniteModel
  first_component : SmoothHypersurfaces2.ValuationCompactness
  valuationResult : SmoothHypersurfaces2.LogDerivativeExpansion
  radiusInput : SmoothHypersurfaces2.FrameOfAlgebraicClosure
  mem_range_of_mem_all_dvr : ProjectiveVarieties2.DvrIntersectionCriterion
  patchAux : ProjectiveVarieties2.IntegralClosureFinite
  holomorphicInput : ProjectiveVarieties2.DerivationPreservesIntegrality
  holomorphic : ProjectiveVarieties2.DerivationTagIntegrality
  rings : ProjectiveVarieties2.StableAlgebraLocalization
  baseData3 : ProjectiveVarieties2.LogDerivativeUnitCover
  chartChoice : B.DerivationFrameCover
  left_supplement_of_base : UniformBounds2.DualDerivationsAndJacobianChange
  valuation_div_eq_one_iff : UniformBounds2.jacobianBoundOrAdaptedBasis
  dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties
  hOrderBound9 : UniformBounds2.localJacobianBoundProperties
  rel : UniformBounds2.BoundedSeminormKernelGenerators
  toTensor2 : UniformBounds2.BaseChangeProperties2
  pow : UniformBounds2.GenericCompositumExists
  eta : UniformBounds2.derivationPreservationEtaleAdjoin
  gradingCompat : UniformBounds2.LocalSeparationAndMonogenicity
  shiftDerivation : UniformBounds2.DerivationIntegralityExtends
  derivationDichotomy : UniformBounds2.adaptedBasisOverFieldTower
  level2 : UniformBounds2.uniformGeneralTypeBound
  hDerivSetup : UniformBounds2.ControlAssignmentProperties
  localReduction : UniformBounds2.LocalMonomialFactorization
  jetConstruction : UniformBounds2.ControlledWindowCriterion
  finite_log_jacobian_witnesses : PartialHomomorphisms.FiniteLogJacobianWitnesses

structure ReductionSteps2 : Prop where
  fields : ImportedAssumptions → DerivationIntegrality5
  importedBase : ImportedAssumptions → CompatiblePlaceExtension
  atlas : ImportedAssumptions → DerivationIntegrality5 → AdmissibleSetExistence2
  countableFacts : ImportedAssumptions → RationalConeAlternative
  basePoint3 : ImportedAssumptions → AbsoluteValueExtension
  germ : ImportedAssumptions → Germ
  germBound : ImportedAssumptions → AdmissibleSetExistence2 → RationalConeAlternative → AbsoluteValueExtension → Germ → ControlOrDestabilizingDichotomy
  positive : ImportedAssumptions → EnergyConditionOfTransversality
  tower2 : ImportedAssumptions → DestabilizingSubfoliation2
  spanningFamily : ImportedAssumptions → LocalAlgebraicityStatement
  pointSet : ImportedAssumptions → HilbertGrowthBound
  count : ImportedAssumptions → HilbertGrowthBound → Count2
  constants : ImportedAssumptions → FlatFrameDescent
  restrict : ImportedAssumptions → CoordinateTransferStatement
  frame3 : ImportedAssumptions → ControlImpliesUniformization
  period2 : ImportedAssumptions → ExistsCompatibleWeighting
  lattice3 : ImportedAssumptions → SpecializationIntegrality
  diagonal_bound_of_uniform_inputs : ImportedAssumptions → ReductionIntegralityTransfer
  diagonal : ImportedAssumptions → ExistsCompatibleWeighting → SpecializationIntegrality → ReductionIntegralityTransfer → ModelExistenceStatement
  contra : ImportedAssumptions → NoBoundsOnInvariantSubfield
  base_companion_proof : ImportedAssumptions → ControlOrDestabilizingDichotomy → EnergyConditionOfTransversality → DestabilizingSubfoliation2 → LocalAlgebraicityStatement → Count2 → FlatFrameDescent → CoordinateTransferStatement → ControlImpliesUniformization → ModelExistenceStatement → NoBoundsOnInvariantSubfield → ControlFromVanishingBounds
  chartBound2 : ImportedAssumptions → DerivationIntegrality5 → CompatiblePlaceExtension → RamificationWeightExistence
  chartEnergyBound : ImportedAssumptions → DerivationIntegrality5 → CompatiblePlaceExtension → ChartEnergyDeterminantBound
  localAlgebraicity : ImportedAssumptions → DerivationIntegrality5 → AlgebraicityFromLocalExpansions
  assemble6 : ImportedAssumptions → ControlImpliesUniformization → ControlFromVanishingBounds → RamificationWeightExistence → ChartEnergyDeterminantBound → AlgebraicityFromLocalExpansions → UniformIntegralityBound
  toFrame : ImportedAssumptions → UniformIntegralityBound → RationalFrameIntegrality

theorem cases_of_input_bound (o : ImportedAssumptions) (q : ReductionSteps2) : ControlFromVanishingBounds ∧ RationalFrameIntegrality :=
  have fields2 := q.fields o
  have hChart7 := q.importedBase o
  have atlas2 := q.atlas o fields2
  have hGluing := q.countableFacts o
  have hCompat19 := q.basePoint3 o
  have germ2 := q.germ o
  have hGermCriterion := q.germBound o atlas2 hGluing hCompat19 germ2
  have hPositive2 := q.positive o
  have hTowerInput2 := q.tower2 o
  have compData := q.spanningFamily o
  have quotientData := q.pointSet o
  have countData := q.count o quotientData
  have hConstants := q.constants o
  have restriction := q.restrict o
  have hFrameInput2 := q.frame3 o
  have hDiagonalLeft := q.period2 o
  have hDiagonalRight := q.lattice3 o
  have hDiagonal2 := q.diagonal o hDiagonalLeft hDiagonalRight (q.diagonal_bound_of_uniform_inputs o)
  have hContra := q.contra o
  have hBaseCompanion := q.base_companion_proof o hGermCriterion hPositive2 hTowerInput2 compData countData hConstants restriction hFrameInput2 hDiagonal2 hContra
  have hExpansion19 := q.chartBound2 o fields2 hChart7
  have hExpansionDegree := q.chartEnergyBound o fields2 hChart7
  have hExpansionAux3 := q.localAlgebraicity o fields2
  have hFrameData := q.assemble6 o hFrameInput2 hBaseCompanion hExpansion19 hExpansionDegree hExpansionAux3
  have hFrame15 := q.toFrame o hFrameData
  ⟨hBaseCompanion, hFrame15⟩

end ProjectiveVarieties2.K
