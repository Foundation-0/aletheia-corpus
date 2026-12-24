/- Reading edition
Defines discrete reduction valuations of smooth models, uniqueness of reductions and of
semilinear automorphisms, tame inertia triviality, and the bundle of imported foundational
facts assembled into the main height results.
-/

import P.Varieties.G.GeneralTypeSpecializationStatements
import P.Hypersurfaces.A.ArithmeticOrbitFinitenessAssembly
import P.AdditionalResults.U.UniformGeneralTypePointBounds

noncomputable section

open MvPolynomial NumberField IsDedekindDomain SmoothHypersurfaces2 IntermediateField

namespace ProjectiveVarieties2.B

def FinitelyManyDescentFields : Prop := ∀ (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω]
  [Algebra Ω R] [Algebra K R] [IsScalarTower K Ω R] (T : Set K) (𝓕 : Set (IntermediateField K R)), BoundedDegreeUnramifiedFiniteness K → T.Finite →
  Finite (R ≃ₐ[Ω] R) → (∀ W ∈ 𝓕, UniformBounds2.FinitelyGeneratedExtension K W ∧ UniformBounds2.FinitenessOverClosure K W ∧ adjoin Ω (W : Set R) = ⊤) →
  (∀ W ∈ 𝓕, ∀ W' ∈ 𝓕, ∀ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), (∀ t ∈ T, algebraMap K Ω t ∈ O) →
    ActsTriviallyOnResidueField O σ → (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
    (∀ w ∈ W, α w = w) → (∀ w ∈ W', β w = w) → α = β) → 𝓕.Finite

def IsReductionValuationRing {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {O : ValuationSubring K} (π : O) (J : Ideal (Poly2 N O))
    (x : Fin N → R) (V : ValuationSubring R) : Prop := IsDiscreteValuationRing V ∧ UniformBounds2.IsValuationUniformizer V (algebraMap K R π) ∧
  (∀ (f : Poly2 N O) (m : ℕ) l, f.IsHomogeneous m → aeval x (map O.subtype f) / x l ^ m ∈ V ∧
    (V.valuation (aeval x (map O.subtype f) / x l ^ m) < 1 ↔ f ∈ hom_isSaturated (J ⊔ Ideal.span {C π}))) ∧
  ∀ w ∈ V, ∃ (f g : Poly2 N O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ g ∉ hom_isSaturated (J ⊔ Ideal.span {C π}) ∧
    w = aeval x (map O.subtype f) / aeval x (map O.subtype g)

def ForDvrReductions (Q : ∀ (N _n : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (O : ValuationSubring K) (_ : O)
    (_ : Ideal (Poly2 N O)) (_ : Fin N → R), Prop) : Prop := ∀ (N n d : ℕ) (K R : Type) [Field K] [CharZero K] [Field R]
  [Algebra K R] (O : ValuationSubring K) (π : O) (I : Ideal (Poly2 N K)) (x : Fin N → R), IsDiscreteValuationRing O →
    Irreducible π → importedIsModel n d 0 0 I → SmoothCase2.ImportedIsSmooth n (I.comap (map O.subtype)) → BirationalCase2.IsHomogeneousGenericPoint I x →
      Q N n K R O π (I.comap (map O.subtype)) x

def ExistsReductionValuationRing : Prop := ForDvrReductions fun _ _ _ _ _ _ _ _ π J x => ∃ V, IsReductionValuationRing π J x V

def JacobianValuationBound {n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (O : ValuationSubring K) (V : ValuationSubring R)
    (D : Fin n → Derivation K R R) : Prop := ∃ ρ : R, ρ ≠ 0 ∧
  (∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (DerivationHeights.Frame2.J.map_log_jacobian_det D u) ≤ V.valuation ρ) ∧ ∀ m g, UniformBounds2.TaggedIndex D m (fun _ => 1) g →
    V.valuation g ≤ V.valuation ρ ^ m → ∀ V' : ValuationSubring R, (∀ c ∈ O, algebraMap K R c ∈ V') → UniformBounds2.HasLogJacobianValuationBound D V' m g 1

def DvrJacobianBound : Prop := ForDvrReductions fun _ n K R _ _ _ O π J x => ∀ V (y : Fin n → R) (D : Fin n → Derivation K R R),
  IsReductionValuationRing π J x V → UniformBounds2.TranscendenceBasisWithDualDerivations y D → JacobianValuationBound O V D

def ReductionValuationUnique : Prop := ForDvrReductions fun N n K R _ _ _ O π J x => ∀ (d' : ℕ) (I' : Ideal (Poly2 N K)) (x' : Fin N → R) V V',
  importedIsModel n d' 0 0 I' → SmoothCase2.ImportedIsSmooth n (I'.comap (map O.subtype)) → BirationalCase2.IsHomogeneousGenericPoint I' x' →
  Algebra.trdeg K R = n → GT.GeneralType2 K R → IsReductionValuationRing π J x V → IsReductionValuationRing π (I'.comap (map O.subtype)) x' V' → V = V'

def TameInertiaTrivial : Prop := ∀ (R : Type) [Field R] (V : ValuationSubring R) (π : R) (γ : R ≃+* R) (e : ℕ),
  IsDiscreteValuationRing V → UniformBounds2.IsValuationUniformizer V π → γ π = π → ActsTriviallyOnResidueField V γ → γ ^ e = 1 → V.valuation (e : R) = 1 → γ = 1

def SemilinearAutomorphismUnique : Prop := ∀ (N n d : ℕ) (K Ω R : Type) [Field K] [NumberField K] [Field Ω] [Field R] [Algebra K Ω]
  [IsAlgClosure K Ω] [Algebra Ω R] [Finite (R ≃ₐ[Ω] R)] (S : Finset (HeightOneSpectrum (𝓞 K))) (I I' : Ideal (Poly2 N K))
  (x x' : Fin N → R) (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), BirationalCase2.IsAdmissibleVariety n d S I →
  BirationalCase2.IsAdmissibleVariety n d S I' → BirationalCase2.IsHomogeneousGenericPoint (I.map (map (algebraMap K Ω))) x →
  BirationalCase2.IsHomogeneousGenericPoint (I'.map (map (algebraMap K Ω))) x' →
  O.valuation ((Nat.card (R ≃ₐ[Ω] R) * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : Ω) = 1 → ActsTriviallyOnResidueField O σ →
  (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
  (∀ i j, α (x i / x j) = x i / x j ∧ β (x' i / x' j) = x' i / x' j) → α = β

structure ImportedFoundations : Prop extends DirectionsIncluded, UniformBoundInputs where
  holomorphic : DerivationTagIntegrality
  rings : StableAlgebraLocalization
  product : AlgebraicTaggedBound
  root : HasBoundedImplicitDerivative
  baseData4 : SmoothImpliesNormal
  localData4 : SmoothChartsGiveEquations
  patchData : LocalChartUnitExists
  resolve : SmoothChartCoverExists
  eq_zero_of_bounded_coefficients : SaturationDescends
  jacobianData : TranscendentalJacobianIntegralBound
  comparisonData2 : LocalAnalyticChartExists
  directionsCover : chartDerivativeAndLocalization
  period_representation_bounds : HolomorphicSpecialization
  bounded : Bounded2
  baseData3 : LogDerivativeUnitCover
  connectionData : logChartDirectionalBound
  mainInput : iterateBoundOfDirectionalBound
  shiftInput : algClosedIntegralTensorExistence
  boundInputs : SimultaneousExtensionExists
  mem_range_of_mem_all_dvr : DvrIntersectionCriterion
  patchAux : IntegralClosureFinite
  holomorphicInput : DerivationPreservesIntegrality
  reductionData : logTensorDescent
  directionsData : AffineChartSmooth
  hGluingAux : GenericSmoothLift
  glue : SmoothHypersurfaces2.BoundedMatrixApproximation
  finiteContainment : SmoothHypersurfaces2.FinitelyGenInertiaFiniteness
  additionLawsExistIff : W.SmoothnessLaws
  cut : W.CutOutInWeight2
  orderInput : W.generatorsCutOutReduction
  order : W.Order
  etaInput : W.degreeUpgradeWithGoodReduction
  eta : UniformBounds2.derivationPreservationEtaleAdjoin
  galoisInput2 : UniformBounds2.LocalSeparationAndMonogenicity
  shiftDerivation : UniformBounds2.DerivationIntegralityExtends
  splitInput2 : UniformBounds2.adaptedBasisOverFieldTower
  sub : UniformBounds2.GeneralTypeStableUnderBaseChange
  down : UniformBounds2.GeneralTypeDescends
  generic_constancy_of_general_type : UniformBounds2.GeneralPosition2.GeneralTypeConstructible
  stabilizerCriterion : ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], GT.GeneralType2 k K →
    Finite (K ≃ₐ[k] K)

structure FrameImplications : Prop where
  baseExport : ImportedFoundations → chartIntegralityStatement
  curveExport : ImportedFoundations → chartIntegralityStatement → frameExistsForModels
  heightExport : ImportedFoundations → reembeddingExists
  discExport : ImportedFoundations → reembeddingSmoothLog
  baseExport2 : ImportedFoundations → reembeddingTripleNonvanishing
  domExport : ImportedFoundations → reembeddingRegularPowers
  dom : ImportedFoundations → ArchimedeanBoundFromValuations
  hValInfB : ImportedFoundations → ArchimedeanBoundFromValuations → reembeddingSphereBound
  szpiroExport : ImportedFoundations → IntegralityCertificatesExist
  localExport : ImportedFoundations → JetDerivativeGrowthBound
  globalExport : ImportedFoundations → JetDerivativeGrowthBound → ExceptionalPairCoefficientBound
  assembleExport : ImportedFoundations → UniformLogChartBounds → frameExistsForModels → reembeddingExists → reembeddingSmoothLog → reembeddingTripleNonvanishing → reembeddingRegularPowers → reembeddingSphereBound → IntegralityCertificatesExist → JetDerivativeGrowthBound → UniformSpreadJetBound
  finalExport : ImportedFoundations → IntegralityCertificatesExist → ExceptionalPairCoefficientBound → UniformSpreadJetBound → DerivativeMatrixIntegrality
  spec : ImportedFoundations → Spec
  drop : ImportedFoundations → Spec → ParamCountBaseChangeInvariance
  descend : ImportedFoundations → TranscendenceDescent
  exists_independent_annihilator_tuple : ImportedFoundations → ParamCountBaseChangeInvariance → TranscendenceDescent → IndependentParamsExist
  valuationExport : ImportedFoundations → ParamCountBaseChangeInvariance → MinimalTranscendenceModel
  adaptExport : ImportedFoundations → IntegralityCertificatesExist → DerivativeMatrixIntegrality → MinimalTranscendenceModel → GeneralTypeDerivationIntegrality
  adapt : ImportedFoundations → LocalTranscendenceReduction
  indexedComponent : ImportedFoundations → LocalTranscendenceReduction → IntegralSpecializationExists
  latticeExport : ImportedFoundations → IntegralSpecializationExists → IntegralityFromSpecializations
  integralityExport : ImportedFoundations → MultilinearIntegrality
  growthExport : ImportedFoundations → IntegralityCertificatesExist → Spec → ParamCountBaseChangeInvariance → TranscendenceDescent → IndependentParamsExist → GeneralTypeDerivationIntegrality → IntegralityFromSpecializations → DerivationFrameCover → MultilinearIntegrality → IntegralLogTensorExpansion
  auxExport : ImportedFoundations → LogDerivativeAdjoinDescent → LogTensorInversionBound
  regimeExport : ImportedFoundations → AdjoinHeightControl
  areaExport : ImportedFoundations → GenericPointBaseChange
  periodExport : ImportedFoundations → GenericPointExistence
  modelExport : ImportedFoundations → GenericPointBaseChange → GenericPointExistence → FractionFieldGenericPoint
  comparisonExport : ImportedFoundations → GenericPointBaseChange → FractionFieldGenericPoint → GeneralTypeDescendsFromSpecialization
  fieldData5 : ImportedFoundations → ExistsHypersurfaceModel
  twistExport : ImportedFoundations → RelationSpreadsToSpecialization
  countExport : ImportedFoundations → GenericPointBaseChange → ExistsHypersurfaceModel → RelationSpreadsToSpecialization → SpecializationNumberFieldBounds
  combineExport : ImportedFoundations → IntegralityCertificatesExist → IntegralLogTensorExpansion → SpecializedRatioHeightBound → GenericPointBaseChange → GeneralTypeDescendsFromSpecialization → SpecializationNumberFieldBounds → AdaptedUniformBounds
  hypersurfaceExport : ImportedFoundations → IntegralGeneratorsBoundedDenominator
  szpiroProofExport : ImportedFoundations → GenericPointBaseChange → GenericPointExistence → IntegralGeneratorsBoundedDenominator → NormalizedGeneratorsOutsideS
  importedHypersurfaceSzpiroProof : ImportedFoundations → AdaptedUniformBounds → NormalizedGeneratorsOutsideS → BirationalCase2.Szpiro2
  companionExport2 : ImportedFoundations → GenericPointBaseChange → GenericPointExistence → BirationalCase2.Szpiro2 → BirationalCase2.FinitenessOverClosure
  squarefreeExport : ImportedFoundations → FinitelyManyDescentFields
  idempotenceCondition : ImportedFoundations → ExistsReductionValuationRing
  jointExport : ImportedFoundations → chartIntegralityStatement → DvrJacobianBound
  companionExport : ImportedFoundations → DvrJacobianBound → ReductionValuationUnique
  dualExport : ImportedFoundations → TameInertiaTrivial
  secondExport : ImportedFoundations → GenericPointBaseChange → GenericPointExistence → ExistsReductionValuationRing → ReductionValuationUnique → TameInertiaTrivial → SemilinearAutomorphismUnique
  second_companion : ImportedFoundations → GenericPointBaseChange → GenericPointExistence → FinitelyManyDescentFields → SemilinearAutomorphismUnique → BirationalCase2.FinitenessOverClosure → BirationalCase2.EquivalentFormFiniteness

theorem uniform_frame_exists (o : ImportedFoundations) (q : FrameImplications) (hSecond4 : UniformLogChartBounds) (hGrowthInput5 : DerivationFrameCover) : IntegralLogTensorExpansion :=
  have hJointInput5 := q.baseExport o
  have hBaseExport := q.curveExport o hJointInput5
  have hHeightExport := q.heightExport o
  have hDiscExport := q.discExport o
  have hBNonzero := q.baseExport2 o
  have hDomExport := q.domExport o
  have hDom := q.dom o
  have hValInf := q.hValInfB o hDom
  have hSzpiroExport := q.szpiroExport o
  have hGlobalInput2 := q.localExport o
  have hGlobalExport := q.globalExport o hGlobalInput2
  have hAssembledExport := q.assembleExport o hSecond4 hBaseExport hHeightExport hDiscExport hBNonzero hDomExport hValInf hSzpiroExport hGlobalInput2
  have hGlobalComparison := q.finalExport o hSzpiroExport hGlobalExport hAssembledExport
  have hSpec := q.spec o
  have hDrop3 := q.drop o hSpec
  have hDescend3 := q.descend o
  have hAnnihilatorTuple := q.exists_independent_annihilator_tuple o hDrop3 hDescend3
  have hValuationExport := q.valuationExport o hDrop3
  have hAdaptExport := q.adaptExport o hSzpiroExport hGlobalComparison hValuationExport
  have hAdapt := q.adapt o
  have hStep := q.indexedComponent o hAdapt
  have hAdaptConsequence := q.latticeExport o hStep
  have hGrowthAux10 := q.integralityExport o
  have hGrowthExport := q.growthExport o hSzpiroExport hSpec hDrop3 hDescend3 hAnnihilatorTuple hAdaptExport hAdaptConsequence hGrowthInput5 hGrowthAux10
  hGrowthExport

theorem cases_of_input_bound (o : ImportedFoundations) (q : FrameImplications) (hGrowthExport : IntegralLogTensorExpansion) (hCountInput4 : SpecializedRatioHeightBound) :
    BirationalCase2.Szpiro2 ∧ BirationalCase2.FinitenessOverClosure ∧ BirationalCase2.EquivalentFormFiniteness :=
  have hJointInput5 := q.baseExport o
  have hSzpiroExport := q.szpiroExport o
  have hAreaExport := q.areaExport o
  have hPeriodExport := q.periodExport o
  have hModelExport := q.modelExport o hAreaExport hPeriodExport
  have hComparisonExport := q.comparisonExport o hAreaExport hModelExport
  have hAux := q.fieldData5 o
  have hTwistExport := q.twistExport o
  have hCountExport := q.countExport o hAreaExport hAux hTwistExport
  have hGrowthCount := q.combineExport o hSzpiroExport hGrowthExport hCountInput4 hAreaExport hComparisonExport hCountExport
  have hSzpiroInput := q.hypersurfaceExport o
  have hSzpiroProofExport := q.szpiroProofExport o hAreaExport hPeriodExport hSzpiroInput
  have hSzpiroConsequence := q.importedHypersurfaceSzpiroProof o hGrowthCount hSzpiroProofExport
  have hAreaPeriod := q.companionExport2 o hAreaExport hPeriodExport
  have hSquarefreeExport := q.squarefreeExport o
  have hDualImported := q.idempotenceCondition o
  have hJointExport := q.jointExport o hJointInput5
  have hCompanionExport := q.companionExport o hJointExport
  have hDualExport := q.dualExport o
  have hSecondExport := q.secondExport o hAreaExport hPeriodExport hDualImported hCompanionExport hDualExport
  have hSecondCompanion := q.second_companion o hAreaExport hPeriodExport hSquarefreeExport hSecondExport
  ⟨hSzpiroConsequence, hAreaPeriod hSzpiroConsequence, hSecondCompanion (hAreaPeriod hSzpiroConsequence)⟩

end ProjectiveVarieties2.B
