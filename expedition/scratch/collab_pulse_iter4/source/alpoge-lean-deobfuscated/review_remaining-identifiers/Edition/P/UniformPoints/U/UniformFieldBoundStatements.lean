/- Reading edition
Defines valuation height comparisons, local approximation conditions, and successive
uniform bounds leading to an explicit recursive statement for fields of general type.
-/

import P.UniformPoints.U.UniformLevelBoundReduction
import P.UniformPoints.E.ExplicitConstantsSectionGeneration
import P.UniformPoints.I.IteratedAckermannBounds

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.W
open MvPolynomial IntermediateField Set GT Module
open UniformBounds2 (ForAllFieldExtensions ForAllAlgClosedCharZero ForAllFinGenExtensions ForAllDerivationBases PrimeDefects TranscendenceBasisWithDualDerivations FinitelyGeneratedExtension HasLogJacobianValuationBound TaggedIndex IsDiscreteValuationRingOver IsValuationAdaptedBasis IsValuationUniformizer PreservesValuationRingOn inWidth HasNonzeroTaggedElement FinitenessOverClosure ht weightedDerivationSpace)
open BoundContext (defectIdeal Over maxValuation2)
open DerivationHeights.Frame2.J (map_log_jacobian_det)
open Fintype (card)
open Coordinates4 (Qbar)
open scoped Classical
def HasUniformBound (d : ℕ) (P : ℕ → ℕ → Prop) : Prop := ∃ c : ℕ → ℕ, (∀ s, c s ≤ E (100 ^ d) s) ∧ ∀ s, P s (c s)
section cmFieldPropertiesProof
variable (k : Type) {K ι κ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ]
def Db (z : ι → K) (c : ℕ) (x : κ → K) : Prop := ∃ φ ≠ (0 : K), ∀ O, Over k O → O.valuation φ * ht x O ≤ ht z O ^ c
def IntegralOverPlaces (A : Finset K) (a : K) : Prop := ∀ O : ValuationSubring K, Over k O → (∀ b ∈ A, b ∈ O) → a ∈ O
def CancellationExtends (F : Set K) (O : ValuationSubring K) : Prop := ∀ δ : Derivation ℤ K K, PreservesValuationRingOn δ O F → PreservesValuationRingOn δ O univ
variable (σ : Type) [Fintype σ] [DecidableEq σ]
def HasAdaptedValuationBasis (A : Finset K) (O : ValuationSubring K) : Prop := (∀ b ∈ A, b ∈ O) ∧ ∃ (u : σ → K) (i : σ), IsValuationAdaptedBasis k O u i ∧ ∀ j ≠ i, u j ∈ A
variable {σ}
structure hGrowthLe2 (T : Set K) (A : Finset K) (β : K) (h : σ → K) : Prop where
  mem : β ∈ A ∧ β ≠ 0 ∧ ∀ i, h i ∈ A
  unit : ∀ O : ValuationSubring K, Over k O → (∀ b ∈ A, b ∈ O) → O.valuation β = 1 → ∀ τ ∈ T ∪ range h, O.valuation τ = 1
  shiftDerivation : ∃ D, TranscendenceBasisWithDualDerivations (k := k) h D ∧ ∀ i, IntegralOverPlaces k A (h i * D i β / β) ∧ ∀ a, IntegralOverPlaces k A a → IntegralOverPlaces k A (h i * D i a)
variable (σ) in
def ApproximableFamily (T Ξ : Set K) : Prop := ∀ O : ValuationSubring K, Over k O → ∃ (A : Finset K) (β : K) (h : σ → K), ↑A ⊆ Ξ ∧ (∀ b ∈ A, b ∈ O) ∧ hGrowthLe2 k T A β h
def AdaptedChart (x : ι → K) (O : ValuationSubring K) (b : ι) (J : σ → ι) : Prop := let y := fun a => x (J a) / x b; isChartPlace k x σ O b ∧ (isIntegralChart k O y ∨ range y ⊆ range x ∧ ∃ i, IsValuationAdaptedBasis k O y i)
variable {k}
def AdmissibleSubspaceSequence (D : σ → Derivation k K K) (x : ι → K) : Prop := ∀ m g, (∀ O b (J : σ → ι), AdaptedChart k x O b J → HasLogJacobianValuationBound D O m g 1) → g ∈ inWidth D m
end cmFieldPropertiesProof

def HeightDominationRules : Prop := ForAllFieldExtensions fun k K _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (z : ι → K) (x : κ → K) c c', (range x ⊆ insert 1 (range z) → Db k z 1 x) ∧ (Db k z c x → (c ≤ c' → Db k z c' x) ∧
  (∀ i, Db k z c ![x i]) ∧ ∀ (μ : Type) [Fintype μ] (w : μ → K), Db k x c' w → Db k z (c * c') w) ∧ ((∀ i, Db k z c ![x i]) → Db k z (card κ * c) x ∧ Db k z (card κ * c) fun I : Finset κ => ∏ i ∈ I, x i) ∧
  ∀ a b, Db k z c ![a] → Db k z c' ![b] → Db k z (c + c') ![a * b] ∧ Db k z (c + c') ![a / b] ∧ Db k z (c + c') ![a - b] ∧ ∀ p, Db k z (p * c) ![a ^ p]
def SupportFromAdaptedValuations : Prop := ForAllDerivationBases fun k K σ _ _ _ _ _ _ _ => ∀ A : Finset K, Algebra.IsAlgebraic (adjoin k (A : Set K)) K → ∀ a, (∀ O, HasAdaptedValuationBasis k σ A O → a ∈ O) → IntegralOverPlaces k A a
def ValuationCancellation : Prop := ForAllFinGenExtensions fun k K σ _ _ _ _ _ => ∀ A O (δ : Derivation k K K), HasAdaptedValuationBasis k σ A O → (∀ R : Subalgebra k K, (∀ b ∈ A, b ∈ R) → adjoin k (R : Set K) = ⊤ → (∀ a ∈ R, a ∈ O ∧ δ a ∈ R) → PreservesValuationRingOn δ O univ) ∧
  ∀ β ≠ (0 : K), O.valuation β < 1 → (∀ b ∈ A, δ b ∈ O) → δ β / β ∈ O → ∀ c, O.valuation (δ c) ≤ O.valuation c
def LocalApproximationEstimates : Prop := ForAllDerivationBases fun k _ σ _ _ _ _ _ h D => ∀ T A β, hGrowthLe2 k T A β h → (∀ i, ∀ τ ∈ T, IntegralOverPlaces k A (h i * D i τ / τ)) ∧
  ∀ O, HasAdaptedValuationBasis k σ A O → (O.valuation β = 1 → isIntegralChart k O h) ∧ (O.valuation β < 1 → ∀ i c, O.valuation (h i * D i c) ≤ O.valuation c)
def ApproximableFamilyRationalExtension : Prop := PrimeDefects fun k F K _ _ _ _ _ _ => ∀ n (t : K) (S : Finset F) (T Ξ : Set F), Transcendental F t → adjoin F {t} = ⊤ → S.Nonempty → (∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → a - a' ∈ T) →
  ApproximableFamily k (Fin n) T Ξ → let j := algebraMap F K; let G := insert 1 ((fun a => t - j a) '' S ∪ image2 (fun a a' => j (a - a')) S S)
    ApproximableFamily k (Fin (n + 1)) (j '' T ∪ (fun a => t - j a) '' S) {w | ∃ c ∈ insert 1 Ξ, ∃ p ∈ G, ∃ q ∈ G, w = j c * p / q}
def ApproximableFamilyFiniteExtension : Prop := PrimeDefects fun k F K _ _ _ _ _ _ => FiniteDimensional F K → ∀ n (T₀ Ξ : Set F) (T : Set K), ApproximableFamily k (Fin n) T₀ Ξ → (∀ O : ValuationSubring K, Over k O →
  (∀ τ ∈ T₀, O.valuation (algebraMap F K τ) = 1) → CancellationExtends (range (algebraMap F K)) O ∧ ∀ τ ∈ T, O.valuation τ = 1) → ApproximableFamily k (Fin n) T (algebraMap F K '' Ξ)
def MonicResolventBound : Prop := ForAllFieldExtensions fun k F _ _ _ => ∀ (d : ℕ) (Δ : Polynomial F), Δ.Monic → Δ.natDegree ≤ d → ∃ (f : Polynomial F) (S : Finset F) (N : ℕ), f.Monic ∧ 0 < f.natDegree ∧ f.natDegree ≤ d.factorial ∧
  S.Nonempty ∧ S.card ≤ d + 1 ∧ Δ * f.derivative ∣ (∏ a ∈ S, (f - Polynomial.C a)) ^ N ∧ ∀ O : ValuationSubring F, Over k O → ∀ γ ≥ 1, (∀ i, O.valuation (Δ.coeff i) ≤ γ) →
    ∀ a ∈ ↑S ∪ range f.coeff, O.valuation a ≤ γ ^ (d + 1) ^ (3 * d)
def hRankMul (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (s : ℕ) (z : Fin n → K) (θ : K) (T : Finset K) : Prop := n ≤ s ∧ IsTranscendenceBasis k z ∧
  adjoin k (insert θ (range z)) = ⊤ ∧ finrank (adjoin k (range z)) K ≤ s ∧ T.card ≤ s ∧ 0 ∉ T ∧ ∀ τ ∈ insert θ T, Db k z s ![τ]
def BoundedExceptionalPolynomial : Prop := ForAllFieldExtensions fun k K _ _ _ => ∀ n s (z : Fin (n + 1) → K) θ T, hRankMul k s z θ T → ∃ p ≠ (0 : MvPolynomial (Fin (n + 1)) k), p.totalDegree ≤ (s + 2) ^ 4 ∧
  ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (aeval z p) = 1 → CancellationExtends (adjoin k (range z) : Set K) O ∧ ∀ τ ∈ T, O.valuation τ = 1
def ApproximableBySmallSet (n s B : ℕ) : Prop := ForAllFieldExtensions fun k K _ _ _ => ∀ (z : Fin n → K) θ T, hRankMul k s z θ T → ∃ Ξ : Finset K, Ξ.card ≤ B ∧ (∀ ξ ∈ Ξ, Db k z B ![ξ]) ∧ ApproximableFamily k (Fin n) (T : Set K) Ξ
def ApproximationBoundSuccessor : Prop := ∀ n s B, ApproximableBySmallSet n ((s + 2) ^ (s + 2) ^ 9) B → ApproximableBySmallSet (n + 1) s ((B + (s + 2) ^ (s + 2) ^ 9) ^ 2)
def UniformApproximationBound : Prop := HasUniformBound 1 fun s B => ∀ n, ApproximableBySmallSet n s B

def RelationDegreeFromSectionGrowth : Prop := HasUniformBound 1 fun s C => forAllGenerators fun k _ σ _ _ _ _ _ _ _ D x => card σ ≤ s → ∀ l u, hasSectionGrowth D s l x u → BoundedAlgebraicRelations2 k C x
def AdaptedValuationEstimates : Prop := forAllGenerators fun k K σ _ _ _ _ _ _ _ D x => ∀ s (y : σ → K) i, 1 ∈ range x → BoundedAlgebraicRelations2 k s x → range y ⊆ range x → {O | IsValuationAdaptedBasis k O y i}.encard ≤ s ∧ ∀ O π, IsValuationAdaptedBasis k O y i → IsValuationUniformizer O π →
  (∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ (s * p.totalDegree) ≤ O.valuation (aeval y p)) ∧ (∀ l, x l ≠ 0 → O.valuation π ^ (s * s) ≤ O.valuation (x l)) ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ s * map_log_jacobian_det D u) ≤ O.valuation (map_log_jacobian_det D y)
def JacobianOrPowerRatioBasis : Prop := ForAllDerivationBases fun k K σ _ _ _ _ _ _ D => ∀ O (v h : σ → K) i N, IsValuationAdaptedBasis k O v i → IsValuationUniformizer O (v i) → (∀ j, h j ∈ O ∧ O.valuation (v i) ^ N ≤ O.valuation (h j)) →
  O.valuation (map_log_jacobian_det D h) ≤ O.valuation (map_log_jacobian_det D v * ∏ j, h j) ∨ ∃ (i₀ : σ) (y : σ → K), IsValuationAdaptedBasis k O y i₀ ∧ y i₀ = h i₀ ∧ ∀ j ≠ i₀, ∃ p ≤ N, ∃ q ≤ N, y j = h j ^ p / h i₀ ^ q
def RestrictedValuationCriterion : Prop := forAllGenerators fun k K σ _ _ _ _ _ _ _ D ξ => ∀ s m g, 1 ∈ range ξ → BoundedAlgebraicRelations2 k s ξ → ApproximableFamily k σ ∅ (range ξ) → (∀ O (u y : σ → K) i, IsValuationAdaptedBasis k O u i →
  ((∀ j ≠ i, u j ∈ range ξ) ∧ range y ⊆ range ξ ∧ isIntegralChart k O y) ∨ (∀ j, ∃ a b, ∃ p ≤ s ^ 4, ∃ q ≤ s ^ 4, u j = ξ a ^ p / ξ b ^ q) → HasLogJacobianValuationBound D O m g 1) → g ∈ inWidth D m
def BoundedAdmissibleExtension : Prop := HasUniformBound 1 fun s C => forAllGenerators fun k K σ ι _ _ _ _ _ _ D ξ => card ι ≤ s → 1 ∈ range ξ → BoundedAlgebraicRelations2 k s ξ → ApproximableFamily k σ ∅ (range ξ) →
  ∃ M ≤ C, ∃ x : Fin M → K, range ξ ⊆ range x ∧ Db k ξ C x ∧ AdmissibleSubspaceSequence D x

def UniformRelationDegreeForRatios : Prop := HasUniformBound 1 fun σ C => ForAllAlgClosedCharZero fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  UniformBounds2.GeneralPosition2.CutOutInWeight2 σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → (∀ i, (a i).totalDegree ≤ σ) → b.totalDegree ≤ σ → BoundedAlgebraicRelations2 k C fun i => aeval ξ (a i) / aeval ξ b
def sectionsInBoundedSpan : Prop := HasUniformBound 1 fun σ c => ∀ N ≤ σ, ∀ m ≤ σ, ForAllDerivationBases fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ UniformBounds2.toFamily2 k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ σ ∧ aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, TaggedIndex D m (fun O => UniformBounds2.ht ξ O ^ (2 * N * m)) g → d * g ∈ Submodule.span k (insert 1 (range ξ)) ^ c
def BoundedIrreducibleCover : Prop := HasUniformBound 2 fun σ B => ForAllAlgClosedCharZero fun k _ => Uncountable k → ∀ N ≤ σ, ∀ X : Set (Fin N → k), UniformBounds2.GeneralPosition2.CutOutInWeight2 σ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, Coordinates4.Irred2 X Z ∧ UniformBounds2.GeneralPosition2.CutOutInWeight2 B Z
def boundedRepresentatives : Prop := HasUniformBound 3 fun σ B => ForAllAlgClosedCharZero fun k _ => Uncountable k → ∀ N ≤ σ, ∀ X : Set (Fin N → k), UniformBounds2.GeneralPosition2.CutOutInWeight2 σ X → ∃ S : Set (Fin N → k), S.encard ≤ B ∧ ∀ x ∈ X, ∃ s ∈ S, x = s ∨ CurveConnected X x s
def primitiveSpecializationsDefinable : Prop := HasUniformBound 1 fun σ B => ForAllAlgClosedCharZero fun k _ => ∀ (τ ι ν : Type) [Fintype τ] [Fintype ι] [Fintype ν] (N : MvPolynomial (τ ⊕ ι ⊕ ν) k), card τ + card ι + card ν ≤ σ → N.totalDegree ≤ σ → ∀ δ,
  ∃ M ≤ B, ∃ (X : Set (Fin M → k)) (e : ν ↪ Fin M), UniformBounds2.GeneralPosition2.CutOutInWeight2 B X ∧ (· ∘ e) '' X = {t | ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), PrimitiveOfCoeffDegree δ P ∧ specializeParams4 t N = C c * P}
def boundedVectorComparison : Prop := HasUniformBound 4 fun s B => ForAllFinGenExtensions fun k K σ _ _ _ _ _ => IsAlgClosed k → Uncountable k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → BoundedAlgebraicRelations2 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ UniformBounds2.toFamily2 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, isChartPlace k x σ O b → O.valuation φ * maxValuation2 O (U j) ^ J ≤ maxValuation2 O (U i) ^ J * ht x O ^ g
def UniformQuotientDenominatorBound : Prop := HasUniformBound 1 fun s a => ForAllDerivationBases fun k K σ _ _ _ _ _ _ D => card σ ≤ s → ∀ (ι : Type) [Fintype ι] (x : ι → K) l u b (J : σ → ι), hasSectionGrowth D s l x u → let y := fun i => x (J i) / x b
  AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ inWidth D (l * j), ∀ t' ∈ inWidth D (l * j), ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧ ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)
def ForAllEmbeddedDomainCoordinates (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → ∀ M, (Fin M → K) → ℕ → Prop) : Prop :=
  ForAllDerivationBases fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Uncountable k → Nonempty σ → ∀ M ≤ s, ∀ (x : Fin M → K) l u, 1 ∈ range x → adjoin k (range x) = ⊤ → AdmissibleSubspaceSequence D x → BoundedAlgebraicRelations2 k s x → hasSectionGrowth D s l x u → hDivLe D s x →
    p k K σ D M x l
def iteratedSectionImprovement : Prop := HasUniformBound 2 fun s e => ForAllEmbeddedDomainCoordinates s fun k K σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, AdaptedChart k x O b J → IsValuationUniformizer O π → ConductorBoundAtPowers D (l * (2 * s + 1)) O π ∨
  ∃ r ≤ e * (2 * s + 1), ((isIntegralChart k O fun a => x (J a) / x b) → r = 0) ∧ ∃ g, TaggedIndex D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ r * x b ^ (s + 4 * card σ * e) * map_log_jacobian_det D u ^ (m + 2 * e)) ≤ O.valuation g
def boundedSectionSpan : Prop := HasUniformBound 2 fun s B => ForAllEmbeddedDomainCoordinates s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, UniformBounds2.toFamily2 k U = weightedDerivationSpace D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ UniformBounds2.toFamily2 k x ^ B
def integralFunctionsAlgebraic : Prop := ∀ s, ForAllEmbeddedDomainCoordinates s fun k K σ _ _ _ _ _ D M x l => ∀ j, ∀ f : K, (∀ O b (J : σ → Fin M) π, AdaptedChart k x O b J → IsValuationUniformizer O π → ConductorBoundAtPowers D (l * j) O π ∨ f ∈ O) → IsAlgebraic k f
def uniformLevelBound : Prop := HasUniformBound 5 fun s B => ForAllEmbeddedDomainCoordinates s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ B
def complexLevelBound : Prop := HasUniformBound 6 fun s B => SectionGrowthLevelBound s B True ℂ
def generalFieldLevelBound : Prop := HasUniformBound 7 fun s B => ∀ (k : Type) [Field k] [Algebra Qbar k], FinitelyGeneratedExtension Qbar k → SectionGrowthLevelBound s B False k
def computableLevelFromGrowth : Prop := ∃ C : ℕ → ℕ → ℕ, (∀ n m, C n m ≤ E 100 (n + m)) ∧ ∀ n, ∀ m > 0, (∀ d < n, GeneralTypeLogT d m) → ForAllDerivationBases fun k K σ _ _ _ _ _ _ D => ∀ [Algebra Qbar k], FinitelyGeneratedExtension Qbar k → FinitenessOverClosure k K → GeneralType2 k K → card σ = n →
  ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (inWidth D w) → ∃ l > 0, l ≤ C n m * μ ∧ HasNonzeroTaggedElement k K l
def ExplicitGeneralTypeLevelRecursion : Prop := ∃ f : ℕ → ℕ → ℕ, (∀ n m, f n m ≤ E (100 ^ 8) (n + m)) ∧ ∀ n, ∀ m > 0, (∀ d < n, GeneralTypeLogT d m) → 0 < f n m ∧ GeneralTypeLogT n (f n m)
def uniformFromCore : Prop := ExplicitGeneralTypeLevelRecursion → UniformGenerationBound
end UniformPoints2.W
