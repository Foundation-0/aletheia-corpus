/- Reading edition
Specifies chain identities, weight estimates, and displacement bounds used to construct
prime frames avoiding divisors of a prescribed nonzero integer.
-/

import P.Arithmetic.P.PrimeFrameAndLayeredCoordinatesPart2
import P.Arithmetic.F.FiltrationAndShearTransferLawsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

section
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
structure ChainLayout : Prop where
  hRowBounds : ∀ l, 1 ≤ slotExponent K τ l ∧ slotExponent K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ slotExponent K τ l ∧ slotExponent K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  hChainInj : ∀ β β' i i', i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 → chainIndex K dep β i = chainIndex K dep β' i' → β = β' ∧ i = i'
  hChainNeInr : ∀ β β' i, chainIndex K dep β i ≠ .inr (β', true)
  hChainSucc : ∀ x : DigitLayerIndex K dep, chainIndex K dep x.1 ((x.2 : ℕ) + 1) = .inl x
  hChainLevel : ∀ β i, i ≤ K.Q ^ 13 + 1 → budget K dep (chainIndex K dep β i) = K.kernelMap + i * K.L
  hChainCoord : ∀ β i j, i ≤ slotExponent K τ (G.SignedDigitExpansion.slot β) → action2 K dep τ (chainIndex K dep β i, j) = scaledCoordWeight (G.SignedDigitExpansion.depth3 β) i j
  hTauSlot : ∀ β j, prodA K dep τ (base_proof K dep τ (β, false), j) = scaledCoordWeight (G.SignedDigitExpansion.depth3 β) (slotExponent K τ (G.SignedDigitExpansion.slot β)) j
  hStepRel2 : ∀ (β : SignedDigitExpansion dep) i, InterlacingTails (scaledCoordWeight (n := n) (G.SignedDigitExpansion.depth3 β) (i + 1)) (scaledCoordWeight (G.SignedDigitExpansion.depth3 β) i)
  injective8 : Function.Injective (base_proof K dep τ)
  hRestrict17 : ∀ ω, (∀ α j, rightLayerWeights K dep τ ω (base_proof K dep τ α, j) = exceptionRateNNReal K dep τ ω (α, j)) ∧
    ∀ x, x.1 ∉ Set.range (base_proof K dep τ) → rightLayerWeights K dep τ ω x = 0
  card : Fintype.card (LayeredIndex K dep) ≤ K.Q ^ 15 ∧ Fintype.card (DigitLayerIndex K dep) ≤ K.Q ^ 15 ∧ Fintype.card (IsPlaneNorm dep) ≤ K.Q ^ 15
  size : ∀ x, budget K dep x ∈ K.S.sizes ∧ K.hXAux ≤ budget K dep x
  sum : ∑ x, (activeLayerWeight K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (action2 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (exceptionRateNNReal K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
structure ChainShearIdentities : Prop where
  hCompat36 : ∀ z v, embeddedDigitShear K dep τ z v ∘ base_proof K dep τ = G.survives dep z (v ∘ base_proof K dep τ)
  hShearInl : ∀ y v x, rightDigitShear K dep y v (.inl x) = v (.inl x)
  hShearCompat : ∀ u y v, chainPowerSum K dep τ u (rightDigitShear K dep y v) ∘ base_proof K dep τ =
    G.survives dep (fun l => y l * u ^ slotExponent K τ l) (chainPowerSum K dep τ u v ∘ base_proof K dep τ)
  hExistsCoeff4 : ∀ u β, ∃ f : (DigitLayerIndex K dep → ℤ) → ℤ, ∀ v, chainPowerSum K dep τ u v (base_proof K dep τ (β, false)) =
    f (v ∘ Sum.inl) + u ^ slotExponent K τ (G.SignedDigitExpansion.slot β) * v (.inr (β, false))
structure WeightBudgetBounds : Prop where
  top_and_neg_decomposition : hRelation3 K.S (prodA K dep τ) (action2 K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  all : K.L * hRelation3 K.S (prodA K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2
  hExceptionBound2 : ∀ ω, hRelation3 K.S (exceptionRateNNReal K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam
  hScaledBound14 : ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) →
    hRelation3 K.S (exceptionRateNNReal K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.SignedDigitExpansion.slot β)) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  weight_bounds : ∀ (N : ℕ) (s t : SignedDigitExpansion dep → ℝ≥0), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    hRelation3 K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧ ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q
end

def layeredChainIndexLaws : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ChainLayout K dep τ
def layeredChainShearLaws : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ChainShearIdentities K dep τ
def layeredWeightEstimates : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → WeightBudgetBounds K dep τ
def supportedWeightExtensionBound : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (N : ℕ) (s t : SignedDigitExpansion dep → ℝ≥0) (ℓ : ℝ), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ → ∃ a : LayeredIndex K dep × Fin n → ℝ≥0,
    (∀ α j, a (base_proof K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧ (∀ x, x.1 ∉ Set.range (base_proof K dep τ) → a x = 0) ∧
    hRelation3 K.S a 0 ≤ N * (K.Q * K.lam) ∧ N * (K.affineHeight2 (budget K dep ∘ base_proof K dep τ) (G.wt dep s t) - 2 * K.invLogPow 10 * K.lam * K.J) ≤
      ℓ * blockMinGramForm K.S (fun x => (a x : ℝ)) fun x => (prodA K dep τ x : ℝ)
def boundedProductExpansionExistence : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → RectangleRepresentation K dep τ → Nonempty (boundedProductExpansion K dep τ)
def ExistsGrowthPrimeAvoidingDivisor : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (weights14 : List (ι → ℝ≥0)) (M : ℤ), weights14.length ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ (q : Nat.Primes) (m : ℕ), Good R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧ ∀ ω ∈ weights14, R.DefectVanishesOn q ω
def LayeredContractionConclusion : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (q : Nat.Primes) (Z : LayeredIndex K dep → IntegerObservable) (pt : A.X q) (u : ℤ) (p δ : ℝ),
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : SignedDigitExpansion dep) (i : ℕ), i + 1 ≤ slotExponent K τ (G.SignedDigitExpansion.slot β) → HasAdaptedRenamingWithSmallDisplacement Z pt
    (fun v => Function.update v (chainIndex K dep β (i + 1)) (v (chainIndex K dep β (i + 1)) + u * v (chainIndex K dep β i))) p δ) →
  HasAdaptedRenamingWithSmallDisplacement Z pt (chainPowerSum K dep τ u) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
def ForwardChainAndDisplacementOfGrowth : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → R.ForwardChain q m ∧
  (∀ g : finiteRenamingGroup, IsAdapted (renameFamily2 g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π → dist (g • R.point2 q m) (R.point2 q m) ≤ m * (3 * K.invLogPow 60)) ∧
  LogWeightedDistanceBound K q (R.point2 q m)
def RenamedShearBound : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ) (g : finiteRenamingGroup),
  IsAdapted (renameFamily2 g R.Z) (map_mem2 (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z) (K.π / 4) → HasBoundedFibers.GridBoundary K.S R.I R.F g⁻¹ (10 * K.π) 1
def NegLocalValueFunctionalBoundsOfGrowth : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m →
  HasBoundedFibers.WittWeightAtLeast K.S R.I (fun y => -localFiltrationValue d q (R.point2 q m) y) ((K.Q : ℝ) ^ 8 * K.lam * K.J) (K.invLogPow 60 * K.J) (K.J / (K.Q : ℝ) ^ 60)
def LocalValueUpperBoundOfGrowth : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → NegLocalFiltrationValueUpperBound K q (R.point2 q m) R.F
def expansionWeightedLowerBound : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → LocalPairingAffineHeightLowerBound K q (R.point2 q m) R.F (budget K dep ∘ base_proof K dep τ)
def smallShearDisplacementExistence : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → HasSmallAdaptedShears K q (fun l => m * slotExponent K τ l) (R.point2 q m) R.F
def towerPointComparisonBounds : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) → R.DefectVanishesOn q ω →
  HasWeightedPointBounds K q (R.point2 q m) R.F ω (R.towerSpan q m ω)
def towerPointShearDisplacementBound : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → ∀ (ω : ι → ℝ≥0) (z : ι → ℤ) (g : finiteRenamingGroup), (∀ l, ω l ≠ τ l → z l = 0) →
  IsAdapted (renameFamily2 g R.Z) (map_mem2 (embeddedDigitShear K dep τ z) R.Z) K.π → Real.log (q : ℕ) * dist (g • R.towerSpan q m ω) (R.towerSpan q m ω) ≤ K.invLogPow 10 * K.J
def exponentBoundsAndShearRenamings : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Admissible6 → RectangleRepresentation K dep τ → ∀ (R : boundedProductExpansion K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → (∀ l, τ l * K.J ≤ (m * slotExponent K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * slotExponent K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → ℤ) → finiteRenamingGroup, mv 0 = 1 ∧
  ∀ z, HasScaledCoefficientBound K q (fun l => m * slotExponent K τ l) z →
    IsAdapted (renameFamily2 (mv z) R.Z) (map_mem2 (embeddedDigitShear K dep τ z) R.Z) K.π ∧ IsAdapted (renameFamily2 (mv z) R.F) (G.survives dep z R.F) K.π
def primeFrameExistenceAvoidingDivisors : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : ValueContext d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → RectangleRepresentation K dep τ → ∀ (weights14 : List (ι → ℝ≥0)) (M : ℤ), weights14.length ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) →
  ∃ a : LocalGeodesicModel K dep τ, ¬ ((a.q : ℕ) : ℤ) ∣ M ∧ ∀ ω ∈ weights14, (∀ l, ω l = τ l ∨ ω l = 0) → a.HasAlmostFixedWeightedPoint ω

end ArithmeticCore.E.InfiniteDepthScaling
