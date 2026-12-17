/- Reading edition
Formulates weak-limit, density-zero, Lipschitz and random-coefficient lemmas for iterated
tensor systems and combines them to construct equidistribution limits and derive the
product smallness criterion.
-/

import P.AdditionalResults.D.DenseSmallAndPreperiodicPoints
import P.AdditionalResults.V.VolumeFiberMeasureAndInterpolationLemmas

set_option autoImplicit false
noncomputable section
namespace Bound2.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal

structure GradedHeightSystem (A : HeightStructureWithFiniteness) {ι κ : Type} [Fintype κ] (p : Ideal (Place2 ι)) (d : ℕ) (S : ℕ → κ → Place2 ι) (η : (ι → ℂ) → ℝ) (g : Place2 ι) (c : ℝ) : Prop where
  two : 2 ≤ d ∧ g ∉ p
  sub : ∀ l, Sub (toFamily2 p (S 0) ^ d ^ l) (toFamily2 p (S l)) ∧ toFamily2 p (S l) ≤ toFamily2 p (S 0) ^ d ^ l
  ht : ∀ x ∈ zeroLocus6 p, eval x g ≠ 0 → 0 ≤ η x ∧ ∀ l, ev (S l) x ≠ 0 ∧ |A.h (ev (S l) x) - d ^ l * η x| ≤ c
def TensorEvaluationAndHeightProperties : Prop := ∀ (A : HeightStructureWithFiniteness) (ι I : Type) [Fintype ι] [Fintype I] d (C : I → HomogeneousConeEndomorphism d) (s : ∀ i, (C i).κ → Place2 ι),
  (∀ (τ : ComplexRingAut) l z k, ev (slotDegree τ (toTensor2 C s l)) z k = ∏ i, (ev (slotDegree τ (C i).F))^[l] (ev (slotDegree τ (s i)) z) (k i)) ∧ ∀ p : Ideal (Place2 ι), p.IsPrime → On2 p C s →
    let η := fun x => ∑ i, logHeight2 A (C i) (ev (s i) x); ∃ g c, GradedHeightSystem A p d (toTensor2 C s) η g c ∧ ∀ p' : Ideal (Place2 ι), p ≤ p' → g ∉ p' → scaleChain A p' C s = gen p' ⊓ comap η (𝓝 0)
def ScaleChainEqualityOfHeightBounds : Prop := GenericFilterBasicFacts → HeightBasicProperties → CanonicalHeightAndIterateProperties → jacobianBoundUnderEmbedding → boundedCommonFieldExtension → TensorEvaluationAndHeightProperties → GenericHeightComparisonForPairs → ScaleChainInvariantUnderReindexing
def ClosedSetRegularity : Prop := ∀ (κ : Type) [Fintype κ] d (F : κ → Place2 κ) (K : Set (κ → ℂ)), 2 ≤ d → (∀ k, (F k).IsHomogeneous d) → IsClosed K → (∀ x ∈ K, ev F x ∈ K ∧ (ev F x = 0 → x = 0) ∧ ∀ c : ℂ, c • x ∈ K) →
  ContinuousOn (inducedMap F d) (K \ {0}) ∧ ∃ c : NNReal, ∀ l, LipschitzOnWith (c ^ l) (fun x => ‖(ev F)^[l] x‖⁻¹ • (ev F)^[l] x) (K ∩ Metric.sphere 0 1) ∧
    ∀ x ∈ K, x ≠ 0 → |Real.log ‖(ev F)^[l] x‖ - d ^ l * inducedMap F d x| ≤ c ∧ inducedMap F d (ev F x) = d * inducedMap F d x ∧ ∀ a : ℂ, a ≠ 0 → inducedMap F d (a • x) = inducedMap F d x + Real.log ‖a‖
abbrev GaussianCoefficientArray (r : ℕ) (κ : Type) (l : ℕ) := Fin (r + 1) → κ → Fin (2 ^ l ^ 2) × Fin (2 ^ l ^ 2)
def ForAllGradedHeightSystems (P : ∀ (_ : HeightStructureWithFiniteness) {ι κ : Type} [Fintype ι] [Fintype κ], Ideal (Place2 ι) → ℕ → ℕ → (ℕ → κ → Place2 ι) → ((ι → ℂ) → ℝ) → Prop) : Prop :=
  ∀ (A : HeightStructureWithFiniteness) (ι κ : Type) [Fintype ι] [Fintype κ] (p : Ideal (Place2 ι)) r d (S : ℕ → κ → Place2 ι) η g c, CoordIndex p r → GradedHeightSystem A p d S η g c → HasDominatingPower p (S 0) → P A p r d S η
def IterateDegreeScalingAndDomination : Prop := ForAllGradedHeightSystems fun _ _ _ _ _ p r d S _ => (∀ j, HasDominatingPower p (S j) ∧ ∀ δ, HasAsymptoticDegree (toFamily2 p (S 0)) r δ → HasAsymptoticDegree (toFamily2 p (S j)) r (d ^ (j * r) * δ)) ∧
  ∀ B : CoordinateRingSubspace p, B.FG → ∃ u > 0, ∀ j, Sub (B ^ d ^ j) (toFamily2 p (S j) ^ u)
def TestFunctionAndDensityFacts : Prop := (∀ (ι : Type) [Fintype ι] u, ∃ (f : Fin 2 → Place2 ι) (c : ComplexRingAut → Fin 2), Measurable c ∧ (∀ k, (f k).totalDegree ≤ 1) ∧
    ∀ (b : ℕ) (t : NNRat) τ, PolynomialPairTest.at ⟨1, ![f (c τ)], ![b + 1], t⟩ τ = truncatedLogAffineNorm u b t) ∧ (∀ S T, HasNaturalDensityZero S → HasNaturalDensityZero T → HasNaturalDensityZero (S ∪ T)) ∧ (∀ S T, S ⊆ T → HasNaturalDensityZero T → HasNaturalDensityZero S) ∧
  ∀ (a : ℕ → ℝ) c, (∀ n, a n ∈ Set.Icc 0 c) → (∀ δ > 0, HasNaturalDensityZero {n | δ < a n}) → Tendsto (mean2 · a) atTop (𝓝 0)
def NormComparisonAndProductLipschitz : Prop := (∀ (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (Place2 ι)) (s : κ → Place2 ι) (q : κ' → Place2 ι) n (τ : ComplexRingAut), toFamily2 p s ^ (n + 1) ≤ toFamily2 p q * toFamily2 p s ^ n →
    ∃ c : ℝ, ∀ z ∈ zeroLocus6 (conjIdeal τ p), ‖ev (slotDegree τ s) z‖ ≤ c * ‖ev (slotDegree τ q) z‖) ∧ ∀ (X I : Type) [MetricSpace X] [Fintype I] (μ : I → Type) [∀ i, Fintype (μ i)] (D : Set X)
  (γ : ∀ i, X → μ i → ℂ) (L : NNReal), let Γ := fun x (k : ∀ i, μ i) => ∏ i, γ i x (k i)
    (∀ x, ‖Γ x‖ = ∏ i, ‖γ i x‖) ∧ ((∀ i, LipschitzOnWith L (fun x => ‖γ i x‖⁻¹ • γ i x) D) → LipschitzOnWith (Fintype.card I * L) (fun x => ‖Γ x‖⁻¹ • Γ x) D)
def RandomCombinationSelection : Prop := ForAllGradedHeightSystems fun A ι κ _ _ p r d S η => ∀ δ (ν : Measure (Fin r → ℂ)) c, (gen p ⊓ comap η (𝓝 0)).NeBot → HasAsymptoticDegree (toFamily2 p (S 0)) r δ → LevelFunction ν c → ∃ b : ℝ, ∀ l (a : GaussianCoefficientArray r κ l),
  ∃ (ζ : Fin (r + 1) → κ → ℂ) (m : ConjugateMeasureFamily ι), let q := fun i => ∑ k, (8 * Fintype.card κ * (((a i k).1 : ℕ) + ((a i k).2 : ℕ) * Complex.I) + ζ i k) • S l k
    (∀ i k, IsOfFinOrder (ζ i k)) ∧ HasDominatingPower p q ∧ (∃ n, toFamily2 p (S l) ^ (n + 1) ≤ toFamily2 p q * toFamily2 p (S l) ^ n) ∧ (∀ τ, IsFiberCountingMeasure (conjIdeal τ p) (slotDegree τ q) ν (d ^ (l * r) * δ) (m τ) ∧
      ∀ g ∉ conjIdeal τ p, m τ {z | eval z g = 0} = 0) ∧
      ∀ j ≤ l, HasGenericHeightDiscrepancyBound A p (S j) (b + b * l ^ 2 * d ^ j / d ^ l) m
def WeakMeasureConvergence {ι : Type} (m : ℕ → Measure (ι → ℂ)) (μ : Measure (ι → ℂ)) : Prop := ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ))
def WeakLimitSupportAndContinuity : Prop := ∀ (ι : Type) [Fintype ι] (m : ℕ → Measure (ι → ℂ)) μ (φ : (ι → ℂ) → ℝ) (Z : Set (ι → ℂ)), (∀ l, IsProbabilityMeasure (m l)) → IsProbabilityMeasure μ → WeakMeasureConvergence m μ → IsClosed Z →
  ((∀ l, m l Zᶜ = 0) → μ Zᶜ = 0) ∧ (μ Z = 0 → Measurable φ → (∃ c, ∀ z, |φ z| ≤ c) → ContinuousOn φ Zᶜ → Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ)))
def SelectedMeasureStability : Prop := ForAllGradedHeightSystems fun A ι _ _ _ p _ d S _ => (∀ ψ : PolynomialPairTest ι, ∃ c : ℝ, ∀ j η m m', HasGenericHeightDiscrepancyBound A p (S j) η m → HasGenericHeightDiscrepancyBound A p (S j) η m' →
    ∫ τ, |∫ z, ψ.at τ z ∂m τ - ∫ z, ψ.at τ z ∂m' τ| ∂A.P ≤ c * Real.sqrt (η / d ^ j)) ∧
  ∀ f : Place2 ι, ∃ c : ℝ, ∀ η m (b : ℕ), HasGenericHeightDiscrepancyBound A p (S 0) η m → (∫ τ, ∫ z, PolynomialPairTest.at ⟨1, ![f], ![b + 1], 1⟩ τ z ∂m τ ∂A.P) * Real.log (b + 1) ≤ c * (η + 1)
def AlmostSureMajorityConvergence : Prop := ∀ (Ω ι : Type) [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℕ → Type) [∀ l, Fintype (B l)] (a₀ : ∀ l, B l)
  (m : ∀ l, B l → Ω → Measure (ι → ℂ)) (ε : ℕ → ℝ), Summable ε → (∀ l a ω, IsProbabilityMeasure (m l a ω)) → let I := fun l a u b t ω => ∫ z, truncatedLogAffineNorm u b t z ∂m l a ω
  (∀ u b t, ∃ c : ℝ, ∀ l a, AEMeasurable (I l a u b t) P ∧ ∀ a', ∫ ω, |I l a u b t ω - I (l + 1) a' u b t ω| ∂P ≤ c * ε l) →
  (∀ u, ∃ c : ℝ, ∀ l a b, (∫ ω, I l a u b 1 ω ∂P) * Real.log (b + 1) ≤ c) → ∀ᵐ ω ∂P, ∃ μ, IsProbabilityMeasure μ ∧ WeakMeasureConvergence (fun l => m l (a₀ l) ω) μ ∧
    ∀ G : ∀ l, Set (B l), (∀ᶠ l in atTop, Fintype.card (B l) ≤ 2 * (G l).ncard) → ∃ a : ∀ l, B l, (∀ᶠ l in atTop, a l ∈ G l) ∧ WeakMeasureConvergence (fun l => m l (a l) ω) μ
def SelectionClosedUnderWeakLimit : Prop := ForAllDimensionData fun ι _ p _ => ∀ (A : HeightStructureWithFiniteness) (κ : Type) [Fintype κ] (s : κ → Place2 ι) η (m : ℕ → ConjugateMeasureFamily ι) (μ : ConjugateMeasureFamily ι), HasDominatingPower p s → (∀ l, HasGenericHeightDiscrepancyBound A p s η (m l)) →
  (∀ᵐ τ ∂A.P, IsProbabilityMeasure (μ τ) ∧ WeakMeasureConvergence (m · τ) (μ τ) ∧ ∀ g ∉ conjIdeal τ p, m 0 τ {z | eval z g = 0} = 0) →
    HasGenericHeightDiscrepancyBound A p s η μ ∧ ∀ᵐ τ ∂A.P, ∀ g ∉ conjIdeal τ p, μ τ {z | eval z g = 0} = 0
def SmallDiscrepancyPointExists : Prop := ForAllGradedHeightSystems fun A ι _ _ _ p _ _ S η => ∀ c μ, (∀ j, HasGenericHeightDiscrepancyBound A p (S j) c μ) → ∀ (ψ : PolynomialPairTest ι), ∀ δ > 0, ∃ (ρ : ℕ) (β : Fin ρ → Place2 ι) (g : Place2 ι), g ∉ p ∧ IsLinearlyIndependentOn β (zeroLocus6 p) ∧
  ∃ ε > 0, ∀ χ, Measurable χ → (∀ τ, |χ τ| ≤ 1) → ∀ T, IsLinearlyIndependentOn β T → (∀ x ∈ T, x ∈ zeroLocus6 p ∧ eval x g ≠ 0 ∧ η x < ε) → ∃ x ∈ T, discrepancyIntegral A μ χ ψ x ≤ δ
def GenericCoefficientLogNormConvergence : Prop := SmallGaussianLinearFormsCountBound → ∀ r (κ : Type) [Fintype κ] d (D : Set (Fin r → ℂ)) (γ : ℕ → (Fin r → ℂ) → κ → ℂ) (u : (Fin r → ℂ) → ℝ) (c : NNReal) (i : ℂ), 2 ≤ d → IsCompact D → i ^ 2 = -1 →
  (∀ l, LipschitzOnWith (c ^ (l + 1)) (fun z => ‖γ l z‖⁻¹ • γ l z) D ∧ ∀ z ∈ D, γ l z ≠ 0 ∧ |Real.log ‖γ l z‖ - (d : ℕ) ^ l * u z| ≤ c) →
  ∃ G : ∀ l, Set (GaussianCoefficientArray r κ l), (∀ᶠ l in atTop, Fintype.card (GaussianCoefficientArray r κ l) ≤ 2 * (G l).ncard) ∧ ∀ (a : ∀ l, GaussianCoefficientArray r κ l) (ζ : ℕ → Fin (r + 1) → κ → ℂ), (∀ᶠ l in atTop, a l ∈ G l) → (∀ l j k, ‖ζ l j k‖ = 1) →
    TendstoUniformlyOn (fun l z => Real.log ‖fun j => ∑ k, (8 * Fintype.card κ * (((a l j k).1 : ℕ) + ((a l j k).2 : ℕ) * i) + ζ l j k) * γ l z k‖ / d ^ l) u atTop D
def EquidistributionLimitAssembly : Prop := GenericFilterBasicFacts → jacobianBoundUnderEmbedding → IterateDegreeScalingAndDomination → TestFunctionAndDensityFacts → NormComparisonAndProductLipschitz → IdealConjugationInvariance → SmallGaussianLinearFormsCountBound → TensorEvaluationAndHeightProperties → ClosedSetRegularity → RandomCombinationSelection → SelectedMeasureStability → AlmostSureMajorityConvergence → SelectionClosedUnderWeakLimit → SmallDiscrepancyPointExists → GenericCoefficientLogNormConvergence → InvariantMeasureProperties
def EquidistributionTransferAssembly : Prop := GenericFilterBasicFacts → TestFunctionAndDensityFacts → LogTestsDetermineWeakConvergence → EquidistributionHeightAndPushforward
def FiniteLinearRelationAssembly : Prop := GenericFilterBasicFacts → HeightBasicProperties → FiniteLinearRelationWitnesses
def ExistsSubsequenceWithMeanConvergence : Prop := ∀ (Ω ι : Type) [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ → Ω → Measure (ι → ℂ)) (μ : Ω → Measure (ι → ℂ)) (S : Set ℕ)
  (D : ℕ → Ω → ℝ≥0∞) (B : ℝ), (∀ n ω, IsProbabilityMeasure (m n ω)) → (∀ᵐ ω ∂P, IsProbabilityMeasure (μ ω)) → HasNaturalDensityZero Sᶜ → (∀ n, AEMeasurable (D n) P ∧ ∫⁻ ω, D n ω ∂P ≤ .ofReal B) →
  (∀ u b t, let e := fun n ω => |∫ z, truncatedLogAffineNorm u b t z ∂m n ω - ∫ z, truncatedLogAffineNorm u b t z ∂μ ω|; (∀ n ∈ S, AEMeasurable (e n) P) ∧ ∀ δ > 0, HasNaturalDensityZero {n ∈ S | δ < ∫ ω, e n ω ∂P}) →
  ∀ᵐ ω ∂P, ∃ N : ℕ → ℕ, StrictMono N ∧ (∃ b, ∀ j, mean2 (N j) (fun n => (D n ω).toReal) ≤ b) ∧
    ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun j => mean2 (N j) fun n => |∫ z, φ z ∂m n ω - ∫ z, φ z ∂μ ω|) atTop (𝓝 0)
def EquidistributionOfAuxiliaryBounds : Prop := GenericFilterBasicFacts → TestFunctionAndDensityFacts → HeightBasicProperties → GenericHeightBoundOfSubordination → jacobianBoundUnderEmbedding → TensorEvaluationAndHeightProperties → EquidistributionHeightAndPushforward → SmallDiscrepancyPointExists → FiniteLinearRelationWitnesses → ExistsSubsequenceWithMeanConvergence → FiniteApproximationPrinciple

def ForAllConePointFamilies (P : ∀ (_ : HeightStructureWithFiniteness) {I Ω : Type} [Fintype I] [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → HomogeneousConeEndomorphism d), (∀ i, (C i).κ → Ω) → Prop) : Prop :=
  ∀ (A : HeightStructureWithFiniteness) (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → HomogeneousConeEndomorphism d) (y : ∀ i, (C i).κ → Ω), 2 ≤ d → (∀ i, y i ≠ 0 ∧ (C i).J ≤ BoundContext.defectIdeal ℂ (y i)) → P A C y
def localChartsCoverPlaces : Prop := ForAllConePointFamilies fun A _ Ω _ _ _ _ C y => ∀ (ι : Type) [Fintype ι] (x : ι → Ω) (s : ∀ i, (C i).κ → Place2 ι) (c : _ → Ω), (∀ i, c i ≠ 0 ∧ (fun k => aeval x (s i k)) = c i • y i) →
  On2 (BoundContext.defectIdeal ℂ x) C s ∧ ((scaleChain A (BoundContext.defectIdeal ℂ x) C s).NeBot ↔ IsAdmissible18 A C y)
def FrequentlyBoundedAffineHeight : Prop := ForAllDimensionData fun ι _ p _ => ∀ A : HeightStructureWithFiniteness, ∃ c, ∃ᶠ x in gen p, A.h (ev (affineCoordinates4 ι) x) ≤ c
def GenericCompatibilityCriterion : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (x : ι → Ω) (y : κ → Ω),
  BoundContext.translateWitt ℂ (Set.range x ∪ Set.range y) = BoundContext.translateWitt ℂ (Set.range x) + BoundContext.translateWitt ℂ (Set.range y) → ∀ (S : Set (ι → ℂ)) (T : Set (κ → ℂ)), (∃ᶠ a in gen (BoundContext.defectIdeal ℂ x), a ∈ S) → (∃ᶠ b in gen (BoundContext.defectIdeal ℂ y), b ∈ T) →
    ∃ᶠ z in gen (BoundContext.defectIdeal ℂ (Sum.elim x y)), z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T
def ProductSmallnessCriterionAssembly : Prop := GenericFilterBasicFacts → HeightBasicProperties → GenericHeightBoundOfSubordination → CanonicalHeightAndIterateProperties → GenericFilterMapOfRationalEvaluation → boundedCommonFieldExtension → DominanceIffAlgebraic → jacobianBoundUnderEmbedding → ScaleChainInvariantUnderReindexing → localChartsCoverPlaces → FrequentlyBoundedAffineHeight → GenericCompatibilityCriterion → ProductSmallnessCriterion
end Bound2.A
