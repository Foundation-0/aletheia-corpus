/- Reading edition
States integral kernel basis bounds, nearby fixed points, simultaneous Diophantine gap
approximation, cell assignment covers and eigenstructure, strip flows, Poincaré series
properties, and implications assembling them into later claims.
-/

import P.PureShimura.R.ReductionCellsPeakFormsAndFourierVanishing
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.N.NumericalDomainAndReductionBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open Metric Filter Topology
def IntegralKernelBasisBounds : Prop := ∀ n, PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 8) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (B : ℕ) (R : Set (Vec2 n ℤ)), (∀ r ∈ R, ∀ i, |r i| ≤ B) → ∃ v : Fin n → Vec2 n ℤ,
  (∀ j, (∀ i, |v j i| ≤ (B + 2) ^ c) ∧ ∀ r ∈ R, r ⬝ᵥ v j = 0) ∧ (∀ x : Vec2 n ℝ, (∀ r ∈ R, frameZeroSet r ⬝ᵥ x = 0) →
    x ∈ Submodule.span ℝ (Set.range fun j => frameZeroSet (v j))) ∧ ∀ K : SquareMatrix n ℤ, (∀ i j, |K i j| ≤ B) → Kᵀ = K →
    (∀ x, (∀ r ∈ R, r ⬝ᵥ x = 0) → (∀ j, x ⬝ᵥ K *ᵥ v j = 0) → x = 0) → ∃ N : ℕ, 0 < N ∧ N ≤ (B + 2) ^ c ∧
      ∀ a : Vec2 n ℤ, ∃ b, (∀ r ∈ R, r ⬝ᵥ b = 0) ∧ ∀ j, (N • a - b) ⬝ᵥ K *ᵥ v j = 0
theorem IntegralKernelBasisBounds.to_combined_input : IntegralKernelBasisBounds  → boundedIntegralKernelStatement  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance IntegralKernelBasisBounds.coe : Coe (IntegralKernelBasisBounds ) (boundedIntegralKernelStatement ) := ⟨IntegralKernelBasisBounds.to_combined_input⟩
def UniqueFixedPointNearby : Prop := uniformInDimension (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 8)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D => ∀ x ∈ D.X, ∀ v, c * domainSeparation D x v ≤ 1 → ∃ x' ∈ D.X, domainSeparation D x x' ≤ c * domainSeparation D x v ∧
  (∀ y ∈ D.X, ad D.L ℝ v *ᵥ y = 0 ↔ y = x') ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x' *ᵥ w = 0
theorem UniqueFixedPointNearby.to_combined_input : UniqueFixedPointNearby  → CharacterizationStatement  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance UniqueFixedPointNearby.coe : Coe (UniqueFixedPointNearby ) (CharacterizationStatement ) := ⟨UniqueFixedPointNearby.to_combined_input⟩
def SmallFixedPointReduction : Prop := NumericalDomainBounds → ReductionTheoryBounds → IntegralKernelBasisBounds → UniqueFixedPointNearby → SmallFixedPointApprox
def FixedPointCountingReduction : Prop := NumericalDomainBounds → ReductionTheoryBounds → BoundedFixedPointRepresentatives
def SimultaneousGapApproximation : Prop := ∀ (ι : Type) [Fintype ι], PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition (Fintype.card ι)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 8) PureShimuraBounds2.WeightedTensor.Condition fun (c₀ : ℕ) => ∀ C : ℕ, PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition (Fintype.card ι)).conj2 (PureShimuraBounds2.WeightedTensor.Condition C)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 8) PureShimuraBounds2.WeightedTensor.Condition fun (e : Fin c₀ → ℕ) => ∀ (τ : ℝ) (l : ι → ℝ), 0 < τ →
  ∃ (s : Fin c₀) (a : ι → ℤ) (φ : ι → ℝ), 0 < e s ∧ (∀ i, |l i - φ i| ≤ e s * τ) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∑ i, m i * φ i = 0) ∧ (0 < ∑ i, m i * a i → C * e s * τ ≤ ∑ i, m i * φ i)
theorem SimultaneousGapApproximation.to_combined_input : SimultaneousGapApproximation  → logGapApproximation  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance SimultaneousGapApproximation.coe : Coe (SimultaneousGapApproximation ) (logGapApproximation ) := ⟨SimultaneousGapApproximation.to_combined_input⟩
def CellAssignmentCover : Prop := ∀ n, PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 24) PureShimuraBounds2.WeightedTensor.Condition fun (c₀ : ℕ) => ∀ C : ℕ, uniformDiscriminantStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 24)) (Sₜ := (PureShimuraBounds2.WeightedTensor.Condition n).conj2 (PureShimuraBounds2.WeightedTensor.Condition C)) fun c D X => D.n ≤ n → ∃ 𝒯 : Finset ℕ, 𝒯.card ≤ c₀ ∧ ∀ y ∈ D.X, ∃ T ∈ 𝒯,
  X + 2 ≤ T ∧ T ≤ (X + 2) ^ c ∧ ∃ y₁ h, CellAssignment D T C y y₁ h
theorem CellAssignmentCover.to_combined_input : CellAssignmentCover  → cellCoverExists  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance CellAssignmentCover.coe : Coe (CellAssignmentCover ) (cellCoverExists ) := ⟨CellAssignmentCover.to_combined_input⟩
def CellAssignmentReduction : Prop := NumericalDomainBounds → SimultaneousGapApproximation → CellAssignmentCover
def CellStabilizerFixesShift : Prop := uniformInDimension (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 8)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D => ∀ T C y y₁ h t, c ≤ C → CellAssignment D T C y y₁ h → hasFamilySizeWithAdvice D (realSquareMatrix t) → hasBoundedDenominator T t → reindexRat t y = y → reindexRat t h = h
theorem CellStabilizerFixesShift.to_combined_input : CellStabilizerFixesShift  → cellRespectsInvolutions  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance CellStabilizerFixesShift.coe : Coe (CellStabilizerFixesShift ) (cellRespectsInvolutions ) := ⟨CellStabilizerFixesShift.to_combined_input⟩
def CellEigenstructureBounds : Prop := uniformInDimension (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 8)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D => ∀ T C y y₁ h s τ κ, 0 < C → CellAssignment D T C y y₁ h → Lie.OrthogonalTripotentDecomposition D.L y₁ h (s := s) τ κ →
  (∀ j, C * Real.log T ≤ τ j) ∧ (∀ μ : ℝ, ∃ S : Set (Vec2 D.n ℤ), (∀ v ∈ S, hPolar D y₁ (frameZeroSet v) ≤ T ^ c) ∧
    ⨆ ν ≥ μ, Module.End.eigenspace (ad D.L ℝ (∑ j, κ j)).mulVecLin ν = Submodule.span ℝ (frameZeroSet '' S)) ∧
  (∃ b : D.NilpotentConeData, EntrywiseAnalyticAt.CuspDirectionData b y₁ (∑ j, κ j) ∧ ∀ j, hPolar D y₁ (frameZeroSet (b.N j)) ≤ T ^ c) ∧ ∀ t, 0 < s → hasFamilySizeWithAdvice D (realSquareMatrix t) → t * t = 1 → hasBoundedDenominator T t →
    reindexRat t y₁ = y₁ → reindexRat t h = h → ∃ (a : D.NilpotentConeData) (j : Fin a.m), reindexRat t (frameZeroSet (a.N j)) = frameZeroSet (a.N j) ∧ T ^ C * hPolar D y (frameZeroSet (a.N j)) ≤ T ^ c
theorem CellEigenstructureBounds.to_combined_input : CellEigenstructureBounds  → cellEigenspaceBounds  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance CellEigenstructureBounds.coe : Coe (CellEigenstructureBounds ) (cellEigenspaceBounds ) := ⟨CellEigenstructureBounds.to_combined_input⟩
def SmallPointNearFixedLocus : Prop := uniformDiscriminantStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 32)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X => ∀ B l y, D.EquivariantBasisChanges D l → hasBoundedDenominator B l → y ∈ IsTrivialOn D (realSquareMatrix l) → ∃ y₁ ∈ IsTrivialOn D (realSquareMatrix l),
  IsReduced2 D ((X + B + 2) ^ c) y₁ ∧ ∀ Z, IsReduced2 D Z y → domainSeparation D y₁ y ≤ (X + B + Z + 2) ^ c
theorem SmallPointNearFixedLocus.to_combined_input : SmallPointNearFixedLocus  → nearbyBoundedFixedPoint  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance SmallPointNearFixedLocus.coe : Coe (SmallPointNearFixedLocus ) (nearbyBoundedFixedPoint ) := ⟨SmallPointNearFixedLocus.to_combined_input⟩
def SmallPointLocusReduction : Prop := NumericalDomainBounds → CellAssignmentCover → CellStabilizerFixesShift → SmallPointNearFixedLocus
def EffectiveTailFlow : Prop := uniformInDimension (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 8)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D => ∀ (a : D.NilpotentConeData) (j : Fin a.m) (s : ℝ), ∀ y ∈ D.X, 0 < s → c * s ^ 2 * hPolar D y (frameZeroSet (a.N j)) ≤ 1 →
  ∃ (β : ℂ → Vec2 D.n ℝ) (p : ℝ → ℝ), Tendsto p atTop atTop ∧ 1 / 2 ≤ p (-s) ∧
    (∀ f, D.IsHolomorphicAtIdentity f → DifferentiableOn ℂ (fun z => f (β z)) {z | -2 * s < z.im}) ∧ ∀ z : ℂ, -2 * s < z.im →
      D.IsAdjointDomainShift (a.coordVal (Pi.single j z)) y (β z) ∧ blockMinGram D (β z) * ‖D.idx5 (D.e2 (a.coordVal (Pi.single j z))) y‖ ^ 2 = p z.im * blockMinGram D y
theorem EffectiveTailFlow.to_combined_input : EffectiveTailFlow  → effectiveRealTailBounds  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance EffectiveTailFlow.coe : Coe (EffectiveTailFlow ) (effectiveRealTailBounds ) := ⟨EffectiveTailFlow.to_combined_input⟩
def TailDecayReduction : Prop := HasPairedFlagTransfer → CellAssignmentCover → CellStabilizerFixesShift → CellEigenstructureBounds → periodicDecayBound → EffectiveTailFlow → ModularFormTailDecay
def PoincareSeriesProperties : Prop := uniformInDimension (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 8)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D => ∀ M a k h (C : ℝ), 0 < M → 3 ∣ M → D.IsHolomorphicAtIdentity h → (∀ y ∈ D.X, ‖h y‖ ≤ C * (1 + ‖y‖) ^ a) →
  c * (a + 1) ≤ k → D.IsAutomorphicForm M k (HasLocalProductExpansion.tensorEval D (D.level2 M) k h) ∧ Control D k (HasLocalProductExpansion.tensorEval D (D.level2 M) k h) ∧ ∀ y ∈ D.X, ∀ v, D.pm D.y₀ *ᵥ v = v →
    HasSum (fun γ : D.level2 M => directionalDeriv D v (EntrywiseAnalyticAt.certificateBoxes D γ.1 k h) y) (directionalDeriv D v (HasLocalProductExpansion.tensorEval D (D.level2 M) k h) y)
theorem PoincareSeriesProperties.to_combined_input : PoincareSeriesProperties  → poincareSeriesConverges  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance PoincareSeriesProperties.coe : Coe (PoincareSeriesProperties ) (poincareSeriesConverges ) := ⟨PoincareSeriesProperties.to_combined_input⟩
def ModularFormDimSqBound : Prop := ∀ D₀, isIrreducibleDatum D₀ → ∀ n, PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 40) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ D ι X k j (f : Fin j → Vec2 D.n ℝ → ℂ), isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X →
  (∀ i, D.IsAutomorphicForm 3 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ^ 2 ≤ (X + 2) ^ c * (k + 1) ^ (2 * domainComplexDimension D + 1)
theorem ModularFormDimSqBound.to_combined_input : ModularFormDimSqBound  → formDimensionSquareBound  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance ModularFormDimSqBound.coe : Coe (ModularFormDimSqBound ) (formDimensionSquareBound ) := ⟨ModularFormDimSqBound.to_combined_input⟩
def DimensionBoundReduction : Prop := HasPairedFlagTransfer → ModelDimensionFormula → QuadraticFieldExtensionBound → NumericalDomainBounds → LocalChartExistence → EmbeddingConjugacy → SmallPointNearFixedLocus → ModularFormTailDecay → IsGenericPair → PeakSectionApprox → BoundedFixedPointRepresentatives → ModularFormDimSqBound
end PureShimura2.SubdataAndModularForms
