/- Reading edition
Defines the propositions of the valuation toolkit, covering Gauss norms, valuation
extensions, trace polynomials, residue sums, pairing bounds and determinant suprema, plus
implication steps and a structure bundling all estimates.
-/

import P.SurfaceInequalities.B.BranchTracePairingsAndLocalEstimates

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open Module ValuedFunctionFields IntermediateField Polynomial
open scoped NNReal Classical

abbrev valuationReal {k : Type} [Field k] (β : Valuation k ℝ≥0) : k → ℝ := fun a => β a

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def IsGaussValuationAt (β : Valuation k ℝ≥0) (x : K) (c : k) (ρ : ℝ) (w : Valuation K ℝ≥0) : Prop :=
  ∀ p, (w (aeval x p) : ℝ) = taylorGaussNorm (valuationReal β) p c ρ

def TracePolyRepresents (X : Frame k K) (φ : K) : Prop := aeval (AdjoinSimple.gen k X.x) (translateWitt X φ) = Algebra.trace k⟮X.x⟯ K φ

def fiberResidueSum (X : Frame k K) (c : k) (η : K) : k := ∑ᶠ (y : Place5 k K) (_ : y.OrderAtLeast3 1 (X.x - algebraMap k K c)), X.residue4 y η

def partialFractionNumerator {s : ℕ} (b r : Fin s → k) : k[X] := ∑ i, C (r i) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (b j))

structure GaussNormProperties (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) : Prop where
  coeff : ∀ p j, β ((taylor c p).coeff j) * ρ ^ j ≤ taylorGaussNorm (valuationReal β) p c ρ
  exists_gauss_norm_eq_weighted_coeff : ∀ p, ∃ j, taylorGaussNorm (valuationReal β) p c ρ = β ((taylor c p).coeff j) * ρ ^ j
  zero : ∀ p, taylorGaussNorm (valuationReal β) p c ρ = 0 ↔ p = 0
  add : ∀ p q, taylorGaussNorm (valuationReal β) (p + q) c ρ ≤ max (taylorGaussNorm (valuationReal β) p c ρ) (taylorGaussNorm (valuationReal β) q c ρ)
  mul : ∀ p q, taylorGaussNorm (valuationReal β) (p * q) c ρ = taylorGaussNorm (valuationReal β) p c ρ * taylorGaussNorm (valuationReal β) q c ρ
  const : ∀ a, taylorGaussNorm (valuationReal β) (C a) c ρ = β a
  lin : ∀ a, taylorGaussNorm (valuationReal β) (Polynomial.X - C a) c ρ = max ρ (β (c - a))
  exists_dualising_nodal_derivation2 : ∀ p, taylorGaussNorm (valuationReal β) (derivative p) c ρ * ρ ≤ taylorGaussNorm (valuationReal β) p c ρ

def ForAllCoveredFrames (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (_ : Frame k K) (s : ℕ), (Fin s → k) → Prop) :
    Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (X : Frame k K) (s : ℕ) (b : Fin s → k),
  GoodReductionData X b → p k K X s b

def AbsValueIsValuation : Prop := ∀ (k : Type) [Field k] (v : AbsoluteValue k ℝ), (∀ n : ℕ, v n ≤ 1) →
  ∃ β : Valuation k ℝ≥0, ⇑v = valuationReal β

def GaussNormProperties2 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ), 0 < ρ → GaussNormProperties β c ρ

def GaussValuationExtension2 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (β : Valuation k ℝ≥0) (x : K) (c : k),
  (∀ ρ > 0, Transcendental k x → Algebra.IsAlgebraic k⟮x⟯ K → ∃ w, IsGaussValuationAt β x c ρ w) ∧
  (IsAlgClosed k → ∀ e ≠ 0, ∀ w, IsGaussValuationAt β x c (β e) w ↔ IsGaussValuation2 β w ((x - algebraMap k K c) / algebraMap k K e))

def TracePowerValuationBound : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k]
  (w₀ : Valuation K ℝ≥0) (φ : K), ∃ w : Valuation K ℝ≥0, (∀ a, w (algebraMap k K a) = w₀ (algebraMap k K a)) ∧
    ∀ i : ℕ, w₀ (algebraMap k K (Algebra.trace k K (φ ^ i))) ≤ w φ ^ i

def TraceRecurrenceAndAnnihilation : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k] (φ : K),
  ∃ e : ℕ → k, e 0 = 1 ∧ (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * Algebra.trace k K (φ ^ (j - i))) ∧
    ∑ j ∈ Finset.range (finrank k K + 1), e j • φ ^ (finrank k K - j) = 0

def ValuationBoundOfPowerTraces : Prop := ∀ (k K Γ : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k]
  [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) (φ : K) (γ : Γ) (N : ℕ), finrank k K ≤ N → w (N.factorial : K) = 1 →
    (∀ i < finrank k K, w (algebraMap k K (Algebra.trace k K (φ ^ (i + 1)))) ≤ γ ^ (i + 1)) → w φ ≤ γ

def TracePolynomialDegreeBound : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (X : Frame k K) (φ : K),
  (∀ y : Place5 k K, y.OrderAtLeast3 0 X.x → y.OrderAtLeast3 0 φ) → TracePolyRepresents X φ ∧
    ∀ m : ℕ, (∀ y : Place5 k K, ¬y.OrderAtLeast3 0 X.x → y.OrderAtLeast3 (m * y.order3 X.x) φ) → (translateWitt X φ).natDegree ≤ m

def TracePolynomialEvalSum : Prop := ForAllCoveredFrames fun k K _ _ _ X _ b => ∀ φ, (∀ y : Place5 k K, y.OrderAtLeast3 0 X.x → y.OrderAtLeast3 0 φ) →
  ∀ c ∉ Set.range b, (translateWitt X φ).eval c = ∑ᶠ (y : Place5 k K) (_ : y.OrderAtLeast3 1 (X.x - algebraMap k K c)), y.val φ

def FrameOrderProperties : Prop := ForAllCoveredFrames fun k K _ _ _ X _ b => Transcendental k X.x ∧ FiniteDimensional k⟮X.x⟯ K ∧ 0 < indexWeight X ∧
  (∀ c, {y : Place5 k K | y.OrderAtLeast3 1 (X.x - algebraMap k K c)}.Finite) ∧ ∀ y : Place5 k K,
    (¬y.OrderAtLeast3 0 X.x → X.K y = -2 ∧ ∀ c, y.order3 (X.x - algebraMap k K c) = -1) ∧
    ∀ c, y.OrderAtLeast3 1 (X.x - algebraMap k K c) → y.OrderAtLeast3 0 X.x ∧ y.val X.x = c ∧ X.K y = y.order3 (X.x - algebraMap k K c) - 1 ∧
      (c ∉ Set.range b → X.K y = 0) ∧ ∀ c' ≠ c, y.order3 (X.x - algebraMap k K c') = 0

def PowerTraceDegreeBound : Prop := ForAllCoveredFrames fun _ _ _ _ _ X s b => ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ i : ℕ,
  TracePolyRepresents X ((φ * exists_conjugating X b ^ w) ^ i) ∧ (translateWitt X ((φ * exists_conjugating X b ^ w) ^ i)).natDegree ≤ (s - 2) * w * i

def ResidueSumRelations : Prop := ForAllCoveredFrames fun k K _ _ _ X _ b => ∀ η ∈ X.R 2 0, ∑ i, fiberResidueSum X (b i) η = 0 ∧ ∀ c ∉ Set.range b,
  ∑ᶠ (y : Place5 k K) (_ : y.OrderAtLeast3 1 (X.x - algebraMap k K c)), y.val η = ∑ i, fiberResidueSum X (b i) η / (c - b i)

def TracePolynomialAndPairingIdentities : Prop := ForAllCoveredFrames fun _ _ _ _ _ X _ b => ∀ η ∈ X.R 2 0, TracePolyRepresents X (η * exists_conjugating X b) ∧
  translateWitt X (η * exists_conjugating X b) = partialFractionNumerator b (fun i => fiberResidueSum X (b i) η) ∧
  translateWitt X (η * exists_conjugating X b ^ 2) = partialFractionNumerator b (fun i => fiberResidueSum X (b i) η) * ∏ j, (Polynomial.X - C (b j)) ∧
  ∀ u, pair2 X b u η = ∑ i, u i * fiberResidueSum X (b i) η

def PairingDerivativeFormula : Prop := ForAllCoveredFrames fun k K _ _ _ X _ b => ∀ (d : Derivation ℤ k k) (a : Derivation ℤ K K), ExtendsDerivation d a →
  a X.x = 0 → ∀ η ∈ X.R 2 0, derivationResidueSum X a η = -∑ i, d (b i) * fiberResidueSum X (b i) η

def NormNonnegAndHomogeneous : Prop := ForAllCoveredFrames fun k _ _ _ _ X _ b => ∀ v : k → ℝ, (∀ a, 0 ≤ v a) → v 0 = 0 →
  (∀ a a', v (a * a') = v a * v a') → ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ a : k,
    (∀ c ρ, 0 ≤ ρ → 0 ≤ auxiliaryImage v X b w φ c ρ ∧ auxiliaryImage v X b w (a • φ) c ρ = v a * auxiliaryImage v X b w φ c ρ) ∧
      0 ≤ maxPairwiseEqualityExponent v X b w φ ∧ maxPairwiseEqualityExponent v X b w (a • φ) = v a * maxPairwiseEqualityExponent v X b w φ

def ValuationAboveGaussBound : Prop := ForAllCoveredFrames fun k _ _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (w : ℕ), ∀ φ ∈ X.R w 0, ∀ c, ∀ ρ > 0,
  ∃ ν, IsGaussValuationAt β X.x c ρ ν ∧ auxiliaryImage (valuationReal β) X b w φ c ρ ≤ ν φ * ρ ^ w

def ValuationComparison : Prop := ForAllCoveredFrames fun k _ _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ), indexWeight X ≤ N → β (N.factorial : k) = 1 →
  ∀ φ ∈ X.R w 0, ∀ c, ∀ ρ > 0, ∀ ν, IsGaussValuationAt β X.x c ρ ν → ν φ * ρ ^ w ≤ auxiliaryImage (valuationReal β) X b w φ c ρ

def IntegralityFromGaussBound : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (β : Valuation k ℝ≥0) (V : ValuationSubring K)
  (x : K) (s m : ℕ) (b : Fin s → k) (i : Fin s) (p : k[X]), (∀ a, algebraMap k K a ∈ V ↔ β a ≤ 1) →
  Function.Injective b → 2 ≤ s → (∀ c, x ≠ algebraMap k K c) → p.natDegree ≤ (s - 1) * m →
  (∀ j, V.valuation (x - algebraMap k K (b i)) ≤ V.valuation (x - algebraMap k K (b j))) →
  (∀ j ≠ i, taylorGaussNorm (valuationReal β) p (b i) (β (b i - b j)) ≤
    (∏ l ∈ Finset.univ.erase i, max (β (b i - b j)) (β (b i - b l)) : ℝ≥0) ^ m) →
      aeval x p / (∏ l ∈ Finset.univ.erase i, (x - algebraMap k K (b l))) ^ m ∈ V

def LocalIntegralityOfNormBound : Prop := ForAllCoveredFrames fun k K _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ) (V : ValuationSubring K),
  indexWeight X ≤ N → β (N.factorial : k) = 1 → (∀ a, algebraMap k K a ∈ V ↔ β a ≤ 1) → ∀ φ ∈ X.R w 0, maxPairwiseEqualityExponent (valuationReal β) X b w φ ≤ 1 →
    ∃ i, φ * (X.x - algebraMap k K (b i)) ^ w ∈ V

def CriticalPointNearRoot : Prop := ∀ (E : Type) [Field E] [IsAlgClosed E] [CharZero E] (w : Valuation E ℝ≥0) (f : E[X]) (N : ℕ)
  (α α' : E), f ≠ 0 → f.natDegree ≤ N → f.IsRoot α → f.IsRoot α' → α ≠ α' →
    ∃ a, (derivative f).IsRoot a ∧ w (N.factorial : E) * w (α - a) ≤ w (α - α')

def RootDerivativeValuationBound : Prop := ∀ (E : Type) [Field E] (w : Valuation E ℝ≥0) (D : Derivation ℤ E E) (α : E) (R : Multiset E)
  (κ γ : ℝ≥0), (∀ a ∈ R, κ * max (w α) (w a) ≤ w (α - a)) → α ≠ 0 →
  (∀ j, γ * w (D (((α ::ₘ R).map fun a => Polynomial.X - C a).prod.coeff j)) ≤
    w (((α ::ₘ R).map fun a => Polynomial.X - C a).prod.coeff j)) → γ * κ ^ R.card * w (D α) ≤ w α

def AlgebraicDerivationBound : Prop := ∀ (E : Type) [Field E] [IsAlgClosed E] [CharZero E] (w : Valuation E ℝ≥0) (D : Derivation ℤ E E)
  (k : Subfield E) (γ : ℝ≥0) (N : ℕ), (∀ a ∈ k, γ * w (D a) ≤ w a) → ∀ α : E, IsIntegral k α →
    (minpoly k α).natDegree ≤ N → γ * w (N.factorial : E) ^ N ^ 2 * w (D α) ≤ w α

def ShiftChainCondition : Prop := ForAllCoveredFrames fun k _ _ _ _ X _ _ => ∀ (β : Valuation k ℝ≥0) (N : ℕ), indexWeight X ≤ N → ∀ c, ∀ ρ > 0, ∀ ν,
  IsGaussValuationAt β X.x c ρ ν → ∀ u, (β (N.factorial : k) : ℝ) ^ N ^ 2 * ν (X.D u) * ρ ≤ ν u

def PartialFractionSumBound : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b r : Fin s → k) (c : k), ∀ ρ > (0 : ℝ),
  β (∑ i with β (b i - c) < ρ, r i) * ∏ j, max ρ (β (c - b j)) ≤ ρ * taylorGaussNorm (valuationReal β) (partialFractionNumerator b r) c ρ

def ResidueSumNormBound : Prop := ForAllCoveredFrames fun k _ _ _ _ X _ b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0, ∀ c, ∀ ρ > (0 : ℝ),
  β (∑ i with β (b i - c) < ρ, fiberResidueSum X (b i) η) * ρ ≤ auxiliaryImage (valuationReal β) X b 2 η c ρ ∧
    β (∑ i with β (b i - c) < ρ, fiberResidueSum X (b i) η * (b i - c)) ≤ auxiliaryImage (valuationReal β) X b 2 η c ρ

def ParentTreeDecomposition : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b : Fin s → k), Function.Injective b →
  ∃ p : Fin s → Fin s, (∀ u r : Fin s → k, ∑ i, r i = 0 →
    ∑ i, u i * r i = ∑ i, (u i - u (p i)) * ∑ l with β (b l - b i) < β (b i - b (p i)), r l) ∧
  ∀ i, p i ≠ i → ∀ l, β (b l - b (p i)) = β (b i - b (p i)) →
    ∃ j, p j = p i ∧ β (b j - b (p i)) = β (b i - b (p i)) ∧ β (b l - b j) < β (b i - b (p i)) ∧
      ∀ j', p j' = p i → β (b l - b j') < β (b i - b (p i)) → j' = j

def WeightedPairingValuationLtOne : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b r u : Fin s → k), Function.Injective b →
  ∑ i, r i = 0 → (∀ i j, β (∑ l with β (b l - b i) < β (b i - b j), r l) * β (b i - b j) ≤ 1) →
  (∀ i (ρ : ℝ), β (∑ l with β (b l - b i) < ρ, r l * (b l - b i)) < 1) → (∀ π, β (dividedDifference4 b u π) ≤ 1) →
  (∀ i j l, β (b i - b j) = β (b i - b l) → β (dividedDifference4 b u (i, j) - dividedDifference4 b u (i, l)) < 1) → β (∑ i, u i * r i) < 1

def PairingEdgeDecomposition : Prop := ForAllCoveredFrames fun k _ _ _ _ X s b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0,
  ∃ Λ : Fin s × Fin s → k, (∀ π, β (Λ π) ≤ maxPairwiseEqualityExponent (valuationReal β) X b 2 η) ∧ ∀ u, pair2 X b u η = ∑ π, dividedDifference4 b u π * Λ π

def PairingValueSmall : Prop := ForAllCoveredFrames fun k _ _ _ _ X s b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0, ∀ u : Fin s → k,
  (∀ i, {ρ | 0 < ρ ∧ 1 ≤ auxiliaryImage (valuationReal β) X b 2 η (b i) ρ}.Finite) → (∀ π, β (dividedDifference4 b u π) ≤ 1) →
  (∀ i j l, β (b i - b j) = β (b i - b l) → β (dividedDifference4 b u (i, j) - dividedDifference4 b u (i, l)) < 1) → β (pair2 X b u η) < 1

def DeterminantSupCharacterization : Prop := ∀ (k : Type) [Field k] (v : k → ℝ) (s r : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k) (n : ℕ),
  (∀ a, 0 ≤ v a) → v 1 = 1 → 0 ≤ logSupDividedDifferenceDet v b u n ∧ ∀ y : ℝ, logSupDividedDifferenceDet v b u n ≤ y ↔ ∀ q ≤ n,
    ∀ (σ : Fin q → Fin r) (τ : Fin q → Fin s × Fin s), v (Matrix.of fun i j => dividedDifference4 b (u (σ i)) (τ j)).det ≤ Real.exp y

def DeterminantLevelOneBound : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s r : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k)
  (c : Fin s × Fin s → k) (ρ : Fin r → k), (∀ a π, β (dividedDifference4 b (u a) π - c π * ρ a) ≤ 1) →
    ∀ n, logSupDividedDifferenceDet (valuationReal β) b u n ≤ logSupDividedDifferenceDet (valuationReal β) b u 1

def AbsValueToValuationStep : Prop := AbsValueIsValuation
def GaussNormStep : Prop := GaussNormProperties2
def GaussExtensionStep : Prop := GluingAndGenusBound.AlgebraicValuationExtension → GaussNormProperties2 → GaussValuationExtension2
def TraceValuationStep : Prop := GluingAndGenusBound.AlgebraicValuationExtension → TracePowerValuationBound
def TraceRecurrenceAndAnnihilation2 : Prop := TraceRecurrenceAndAnnihilation
def TracePowerBoundStep : Prop := TraceRecurrenceAndAnnihilation → ValuationBoundOfPowerTraces
def TracePolynomialStep : Prop := FunctionFieldInputs → TracePolynomialDegreeBound
def FrameOrderPropertiesReduction : Prop := FunctionFieldInputs → GluingAndGenusBound.FrameDifferentOrder → FrameOrderProperties
def TraceEvalSumStep : Prop := FunctionFieldInputs → FrameOrderProperties → TracePolynomialDegreeBound → TracePolynomialEvalSum
def PowerTraceDegreeStep : Prop := FunctionFieldInputs → FrameOrderProperties → TracePolynomialDegreeBound → PowerTraceDegreeBound
def ResidueSumStep : Prop := FunctionFieldInputs → FrameOrderProperties → ResidueSumRelations
def TracePolynomialIdentitiesReduction : Prop := FunctionFieldInputs → FrameOrderProperties → TracePolynomialDegreeBound → TracePolynomialEvalSum → ResidueSumRelations → TracePolynomialAndPairingIdentities
def PairingDerivativeStep : Prop := FunctionFieldInputs → FrameOrderProperties → PairingDerivativeFormula
def TracePairingStep : Prop := FunctionFieldInputs → DerivationLiftProperty → FrameOrderProperties → TracePolynomialAndPairingIdentities → PairingDerivativeFormula → TracePairingAndDerivation
def NormHomogeneityReduction : Prop := FrameOrderProperties → PowerTraceDegreeBound → NormNonnegAndHomogeneous
def UpperGaussBoundStep : Prop := GaussNormProperties2 → GaussValuationExtension2 → TracePowerValuationBound → FrameOrderProperties → PowerTraceDegreeBound → ValuationAboveGaussBound
def LowerGaussBoundStep : Prop := GaussNormProperties2 → ValuationBoundOfPowerTraces → FrameOrderProperties → PowerTraceDegreeBound → ValuationComparison
def IntegralityCriterionStep : Prop := GaussNormProperties2 → IntegralityFromGaussBound
def LocalIntegralityStep : Prop := GaussNormProperties2 → ValuationBoundOfPowerTraces → FrameOrderProperties → PowerTraceDegreeBound → IntegralityFromGaussBound → LocalIntegralityOfNormBound
def CriticalPointStep : Prop := GaussNormProperties2 → CriticalPointNearRoot
def RootDerivativeBoundReduction : Prop := GaussNormProperties2 → RootDerivativeValuationBound
def AlgebraicDerivationStep : Prop := CriticalPointNearRoot → RootDerivativeValuationBound → AlgebraicDerivationBound
def ShiftChainConditionReduction : Prop := FunctionFieldInputs → GluingAndGenusBound.AlgebraicValuationExtension → GaussNormProperties2 → FrameOrderProperties → AlgebraicDerivationBound → ShiftChainCondition
def PartialFractionStep : Prop := GaussNormProperties2 → PartialFractionSumBound
def ResidueNormBoundStep : Prop := GaussNormProperties2 → FrameOrderProperties → ResidueSumRelations → TracePolynomialAndPairingIdentities → PartialFractionSumBound → ResidueSumNormBound
def ParentTreeStep : Prop := ParentTreeDecomposition
def ImplicitChartStep : Prop := ParentTreeDecomposition → WeightedPairingValuationLtOne
def PairingEdgeStep : Prop := ResidueSumRelations → TracePolynomialAndPairingIdentities → NormNonnegAndHomogeneous → ResidueSumNormBound → ParentTreeDecomposition → PairingEdgeDecomposition
def PairingSmallStep : Prop := ResidueSumRelations → TracePolynomialAndPairingIdentities → ResidueSumNormBound → WeightedPairingValuationLtOne → PairingValueSmall
def DeterminantSupStep : Prop := DeterminantSupCharacterization
def DeterminantLevelStep : Prop := DeterminantSupCharacterization → DeterminantLevelOneBound

structure BoxEstimates : Prop where
  init3 : AbsValueIsValuation
  poly : GaussNormProperties2
  normalizedCoordinate2 : GaussValuationExtension2
  normalization3 : TraceRecurrenceAndAnnihilation
  evalSpec : TracePowerValuationBound
  pairing8 : ValuationBoundOfPowerTraces
  characterize : TracePolynomialDegreeBound
  growth6 : TracePolynomialEvalSum
  exists_order_set_card_eq_finrank : FrameOrderProperties
  isolation : PowerTraceDegreeBound
  pairing6 : ResidueSumRelations
  traceForm : TracePolynomialAndPairingIdentities
  quartic : TracePairingAndDerivation
  orderBound6 : NormNonnegAndHomogeneous
  above2 : ValuationAboveGaussBound
  below : ValuationComparison
  powBound2 : LocalIntegralityOfNormBound
  components2 : ShiftChainCondition
  lattice6 : PairingEdgeDecomposition
  edgeStep : PairingValueSmall
  pole : DeterminantSupCharacterization
  assembled2 : DeterminantLevelOneBound

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
