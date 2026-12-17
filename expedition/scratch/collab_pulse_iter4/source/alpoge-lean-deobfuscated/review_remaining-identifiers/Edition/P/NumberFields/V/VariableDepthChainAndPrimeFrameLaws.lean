/- Reading edition
Specifies chain indexing and shear identities with adjusted terminal depths, together with
contraction estimates and conditions for prime frames controlling divisor powers.
-/

import P.NumberFields.B.BoundedFiltrationAndPartialCopyLaws

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints)
open ArithmeticCore.E.InfiniteDepthScaling (scaledCoordWeight hasNormalizedWeights)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

section
variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
structure LayeredChainIndexLaws : Prop where
  hRowBounds : ∀ l, 1 ≤ slotExponent K τ l ∧ slotExponent K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ slotExponent K τ l ∧ slotExponent K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  top_mem : ∀ l, slotExponent K τ l ≤ top K τ l ∧ K.r₀ ≤ top K τ l ∧ top K τ l ≤ K.Q ^ 13 + 1 ∧
    (3 * K.x ≤ slotExponent K τ l * K.L → top K τ l = slotExponent K τ l)
  hInj33 : ∀ β β' i i', i ≤ top K τ (G.SignedDigitExpansion.slot β) → i' ≤ top K τ (G.SignedDigitExpansion.slot β') → chainIndex K dep τ β i = chainIndex K dep τ β' i' →
    β = β' ∧ i = i'
  hChainNe : ∀ β β' i, chainIndex K dep τ β i ≠ .inr (β', true)
  hTop13 : ∀ x : DigitLayerIndex K dep, (x.2 : ℕ) < top K τ (G.SignedDigitExpansion.slot x.1) → chainIndex K dep τ x.1 (top K τ (G.SignedDigitExpansion.slot x.1) - x.2) = .inl x
  chainIndexInlSpec : ∀ β i (x : DigitLayerIndex K dep), i ≤ top K τ (G.SignedDigitExpansion.slot β) → chainIndex K dep τ β i = .inl x →
    x.1 = β ∧ 0 < i ∧ i + x.2 = top K τ (G.SignedDigitExpansion.slot β)
  valueAt : ∀ β i, i ≤ top K τ (G.SignedDigitExpansion.slot β) → budget K dep τ (chainIndex K dep τ β i) = K.kernelMap + i * K.L
  hWeight17 : ∀ β i j, i ≤ top K τ (G.SignedDigitExpansion.slot β) → action2 K dep τ (chainIndex K dep τ β i, j) = scaledCoordWeight (G.SignedDigitExpansion.depth3 β) i j
  hBaseEq7 : ∀ β j, prodA K dep τ (base_proof K dep τ (β, false), j) = scaledCoordWeight (G.SignedDigitExpansion.depth3 β) (top K τ (G.SignedDigitExpansion.slot β)) j
  compat7 : ∀ (β : SignedDigitExpansion dep) i, InterlacingTails (scaledCoordWeight (n := n) (G.SignedDigitExpansion.depth3 β) (i + 1)) (scaledCoordWeight (G.SignedDigitExpansion.depth3 β) i)
  kind : (∀ β i, i < top K τ (G.SignedDigitExpansion.slot β) → IndexIntegrality.int (chainIndex K dep τ β i) = true) ∧
    ∀ α, IndexIntegrality.int (base_proof K dep τ α) = IndexIntegrality.int α
  injective9 : Function.Injective (base_proof K dep τ)
  weightSpec3 : ∀ ω, (∀ α j, rightLayerWeights K dep τ ω (base_proof K dep τ α, j) = exceptionRateNNReal K dep τ ω (α, j)) ∧
    ∀ x, x.1 ∉ Set.range (base_proof K dep τ) → rightLayerWeights K dep τ ω x = 0
  card : Fintype.card (LayeredIndex K dep) ≤ K.Q ^ 15 ∧ Fintype.card (DigitLayerIndex K dep) ≤ K.Q ^ 15 ∧ Fintype.card (IsPlaneNorm dep) ≤ K.Q ^ 15
  size : ∀ x, K.Size2 (IndexIntegrality.int x) (budget K dep τ x) ∧ K.hXAux ≤ budget K dep τ x
  sum : ∑ x, (activeLayerWeight K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (action2 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (exceptionRateNNReal K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
structure LayeredShearIdentities : Prop where
  mapComm2 : ∀ z v, embeddedDigitShear K dep τ z v ∘ Prod.map (base_proof K dep τ) id = pairedCoordinateShear K dep z (v ∘ Prod.map (base_proof K dep τ) id)
  hShearInl2 : ∀ y v x c, rightDigitShear K dep y v (.inl x, c) = v (.inl x, c)
  hColumnMap : ∀ u y v, (∀ l I, I ≠ ∅ → y l I = 0) → mapEmptyColumn (chainPowerSum K dep τ u) (rightDigitShear K dep y v) ∘ Prod.map (base_proof K dep τ) id =
    pairedCoordinateShear K dep (fun l I => y l I * u ^ top K τ l) (mapEmptyColumn (chainPowerSum K dep τ u) v ∘ Prod.map (base_proof K dep τ) id)
  integralCoeffs : ∀ u β, ∃ f : (DigitLayerIndex K dep → ℤ) → ℤ, ∀ v, chainPowerSum K dep τ u v (base_proof K dep τ (β, false)) =
    f (v ∘ Sum.inl) + u ^ top K τ (G.SignedDigitExpansion.slot β) * v (.inr (β, false))
structure WeightedBoundEstimates2 : Prop where
  top_and_neg_decomposition : hRelation3 K.S (prodA K dep τ) (action2 K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  all : K.L * hRelation3 K.S (prodA K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2
  hExceptionBound2 : ∀ ω, hRelation3 K.S (exceptionRateNNReal K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam
  hScaledBound14 : ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) →
    hRelation3 K.S (exceptionRateNNReal K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.SignedDigitExpansion.slot β)) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  weighted_bound_le : ∀ (N : ℕ) (s t : SignedDigitExpansion dep → ℝ≥0), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    hRelation3 K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧ ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q
end

def layeredChainIndexLaws : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → LayeredChainIndexLaws K dep τ
def layeredChainShearLaws : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → LayeredShearIdentities K dep τ
def layeredWeightEstimates : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → WeightedBoundEstimates2 K dep τ
def supportedWeightExtensionBound : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (N : ℕ) (s t : SignedDigitExpansion dep → ℝ≥0) (ℓ : ℝ), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ → ∃ a : LayeredIndex K dep × Fin n → ℝ≥0,
    (∀ α j, a (base_proof K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧ (∀ x, x.1 ∉ Set.range (base_proof K dep τ) → a x = 0) ∧
    hRelation3 K.S a 0 ≤ N * (K.Q * K.lam) ∧ N * (K.affineHeight2 (budget K dep τ ∘ base_proof K dep τ) (G.wt dep s t) - 2 * K.invLogPow 10 * K.lam * K.J) ≤
      ℓ * blockMinGramForm K.S (fun x => (a x : ℝ)) fun x => (prodA K dep τ x : ℝ)
def boundedProductExpansionExistence : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → RectangleRepresentation K dep τ → Nonempty (boundedProductExpansion K dep τ)
def divisorPowersControlledAt {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n) (q : Nat.Primes) (M : A.CoordPolynomial) : Prop :=
  ∀ (u : A.CoordPolynomial) (G : ℕ), u ∣ M → logNorm2 (u ^ G) = G * logNorm2 u ∧ G * (logNorm2 u - K.S.logP2) ≤ logNormAwayFrom q (u ^ G)
def ExistsGrowthPrimeAvoidingDivisor : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (weights17 : List (ι → ℝ≥0)) (M : A.CoordPolynomial), weights17.length ≤ K.Q → M ≠ 0 →
  logNorm2 M ≤ K.Q * K.J → ∃ (q : Nat.Primes) (m : ℕ), Good R q m ∧ divisorPowersControlledAt K q M ∧ ∀ ω ∈ weights17, R.DefectVanishesOn q ω
def LayeredContractionConclusion : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (q : Nat.Primes) (Z : LayeredIndex K dep × K.C → IntegerObservable) (pt : A.X q) (u : ℤ) (p δ : ℝ),
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : SignedDigitExpansion dep) (i : ℕ), i + 1 ≤ top K τ (G.SignedDigitExpansion.slot β) →
    HasAdaptedRenamingWithSmallDisplacement Z pt (mapEmptyColumn (singleCoordinateShear (chainIndex K dep τ β (i + 1)) (chainIndex K dep τ β i) u)) p δ) →
  HasAdaptedRenamingWithSmallDisplacement Z pt (mapEmptyColumn (chainPowerSum K dep τ u)) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
def ForwardChainAndDisplacementOfGrowth : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → R.ForwardChain q m ∧
  (∀ g : finiteRenamingGroup, IsAdapted (renameFamily2 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π →
    dist (g • R.point2 q m) (R.point2 q m) ≤ m * (3 * K.invLogPow 60)) ∧
  LogWeightedDistanceBound K q (R.point2 q m)
def RenamedShearBound : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ) (g : finiteRenamingGroup),
  IsAdapted (renameFamily2 g R.Z) (map_mem2 (mapEmptyColumn (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m))) R.Z) (K.π / 4) →
  K.S.relativeTranslateIndependent R.I₀ R.I R.F g (10 * K.π) 1
def LocalPairingBoundOfApproxInvariance : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → ∀ (T : A.M.F) (ε : ℝ), 0 ≤ ε →
  (∀ l < K.j₀, dist T (R.h l • T) ≤ ε) →
  Real.log (q : ℕ) * (A.bracket2 q).b T (R.point2 q m) ≤ K.invLogPow 11 * K.J * norm2 T.centerByFirstMoment + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε
def NegLocalValueFunctionalBoundsOfGrowth : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m →
  K.S.WittWeightAtLeast R.I (fun y => -A.localFiltrationValue q (R.point2 q m) y) (fun l : Fin K.j₀ => R.h l) (K.invLogPow 11 * K.J)
    ((K.Q : ℝ) ^ 10 * K.lam * K.J) (K.invLogPow 60 * K.J) (K.J / (K.Q : ℝ) ^ 60)
def LocalValueUpperBoundOfGrowth : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → NegLocalFiltrationValueUpperBound K q (R.point2 q m) R.F
def expansionWeightedLowerBound : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → LocalPairingAffineHeightLowerBound K q (R.point2 q m) R.F (budget K dep τ ∘ base_proof K dep τ)
def smallShearDisplacementExistence : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → HasSmallAdaptedShears K q (fun l => m * slotExponent K τ l) (R.point2 q m) R.F
def towerPointComparisonBounds : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) → R.DefectVanishesOn q ω →
  HasWeightedPointBounds K q (R.point2 q m) R.F ω (R.towerSpan q m ω)
def towerPointShearDisplacementBound : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → ∀ (ω : ι → ℝ≥0) (z : ι → K.C → ℤ) (g : finiteRenamingGroup),
  (∀ l, ω l ≠ τ l ∨ top K τ l ≠ slotExponent K τ l → z l = 0) →
  IsAdapted (renameFamily2 g R.Z) (map_mem2 (embeddedDigitShear K dep τ z) R.Z) K.π → Real.log (q : ℕ) * dist (g • R.towerSpan q m ω) (R.towerSpan q m ω) ≤ K.invLogPow 10 * K.J
def exponentBoundsAndShearRenamings : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → (∀ l, τ l * K.J ≤ (m * slotExponent K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * slotExponent K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → K.C → ℤ) → finiteRenamingGroup, mv 0 = 1 ∧
  ∀ z, HasScaledCoefficientBound K q (fun l => m * slotExponent K τ l) 2 z → (∀ l, top K τ l ≠ slotExponent K τ l → z l = 0) ∧
    IsAdapted (renameFamily2 (mv z) R.Z) (map_mem2 (embeddedDigitShear K dep τ z) R.Z) K.π ∧ IsAdapted (renameFamily2 (mv z) R.F) (map_mem2 (pairedCoordinateShear K dep z) R.F) K.π
def primeFrameExistenceAvoidingDivisors : Prop := ∀ {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → RectangleRepresentation K dep τ → ∀ (weights17 : List (ι → ℝ≥0)) (M : A.CoordPolynomial), weights17.length ≤ K.Q → M ≠ 0 →
  logNorm2 M ≤ K.Q * K.J →
  ∃ a : LocalGeodesicModel K dep τ, divisorPowersControlledAt K a.q M ∧ ∀ ω ∈ weights17, (∀ l, ω l = τ l ∨ ω l = 0) → a.HasAlmostFixedWeightedPoint ω

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
