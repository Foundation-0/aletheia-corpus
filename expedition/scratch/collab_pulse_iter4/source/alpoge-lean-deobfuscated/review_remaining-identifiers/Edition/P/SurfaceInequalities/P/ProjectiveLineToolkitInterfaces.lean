/- Reading edition
Defines the propositions describing valuation classes, local rings, compatible generators,
degrees, approximation, height growth, integral generators, models and atlases, together
with their reduction implications and a bundling structure.
-/

import P.SurfaceInequalities.M.ModelDivisorsAndSectionNorms

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def ForAllTranscendentalElements (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t → p L Ω t

def ValuationSubringClassification : Prop := ForAllTranscendentalElements fun L Ω _ _ _ t => ∀ (K : Type) [Field K] [Algebra Ω K] (V : ValuationSubring K),
  (Over L Ω V ↔ ∃ b : NormalizedPlace L t, IsUnitBounded b.1 V) ∧ ∀ b : NormalizedPlace L t, IsUnitBounded b.1 V →
    (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1

def ValuationExtensionExists4 : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b => ∀ V : ValuationSubring F,
  (∀ a, algebraMap Ω F a ∈ V ↔ b a ≤ 1) → (∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V) →
    ∃ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) ∧ ∀ f, (w f < 1 → f ∈ V) ∧ (f ∈ V → w f ≤ 1)

def LocalRingProperties2 : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ x : Place5 Ω F, (∀ f, f ∈ placeValuationSubring x b ↔ x.OrderAtLeast3 0 f ∧ b (x.val f) ≤ 1) ∧ IsUnitBounded b (placeValuationSubring x b) ∧ IsUnitBounded b x.R ∧
    ∀ β, M.Over x β → ∀ a ∈ M.CoordPolynomial β, a ∈ placeValuationSubring x b ∧ a ∈ x.R) ∧
  ∀ β, (∀ f, f ∈ componentPlaceValuationSubring M β ↔ M.v β.1 f ≤ 1 ∧ β.2.OrderAtLeast3 0 (M.red β.1 f)) ∧ IsUnitBounded b (componentPlaceValuationSubring M β) ∧
    (∀ a, a ∈ M.CoordPolynomial β ↔ ∀ V, IsUnitBounded b V → (∀ a' ∈ M.CoordPolynomial β, a' ∈ V) → a ∈ V) ∧
    ∀ a ∈ M.CoordPolynomial β, a ∈ componentPlaceValuationSubring M β ∧ M.ev (S.other4 β) a = M.ev β a ∧ (a⁻¹ ∈ componentPlaceValuationSubring M β → a⁻¹ ∈ M.CoordPolynomial β) ∧
      (M.ev β a ≠ 0 ↔ a ≠ 0 ∧ a⁻¹ ∈ M.CoordPolynomial β)

def orthogonalCore : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ V, IsUnitBounded b V → ∃ β, ∀ a ∈ M.CoordPolynomial β, a ∈ V

def CompatibleGeneratorBasics : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, CompatibleLocalGenerators M G →
  (∀ x β, M.Over x β → negativeWeightDivisor M G x = -x.order3 (G β)) ∧ (∀ β : S.ComponentPlace, componentDivisor M G β.1 β.2 = -M.normalizedReductionOrder Ω β (G β) ∧
    componentDivisor M G (S.other4 β).1 (S.other4 β).2 = -M.normalizedReductionOrder Ω (S.other4 β) (G β) ∧
    componentGeneratorSize M G β.1 = M.v β.1 (G β) ∧ componentGeneratorSize M G (S.other4 β).1 = M.v (S.other4 β).1 (G β)) ∧ (∀ i, componentGeneratorSize M G i ≠ 0) ∧
  (∀ φ, φ ∈ integralSections M G ↔ φ ∈ riemannRochSpace2 Ω (negativeWeightDivisor M G) ∧ normalizedSectionSize M G φ ≤ 1) ∧
  (∀ (c : Ω) φ, normalizedSectionSize M G (c • φ) = b c * normalizedSectionSize M G φ) ∧
  ∀ W : Submodule Ω F, Module.Finite Ω W → HasOrthogonalBasis b (normalizedSectionSize M G) W

def GeneratorDegreeFacts : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, CompatibleLocalGenerators M G → (negativeWeightDivisor M G).indexWeight = ∑ i, componentDegree M G i ∧
  (∀ φ, φ ≠ 0 → ∀ i, {P | M.normalizedReductionOrder Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) ≠ 0}.Finite ∧ ∑ᶠ P, M.normalizedReductionOrder Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) = componentDegree M G i) ∧
  ∀ φ ∈ integralSections M G, ∀ i, M.v i φ = componentGeneratorSize M G i → 0 ≤ componentDegree M G i

def GeneratorMultiplicativity : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ f, f ≠ 0 → CompatibleLocalGenerators M (fun _ => f) ∧ negativeWeightDivisor M (fun _ => f) = -principalDivisor Ω f ∧ ∀ i, componentDegree M (fun _ => f) i = 0) ∧
  ∀ G, CompatibleLocalGenerators M G → (∀ n : ℤ, CompatibleLocalGenerators M (G ^ n) ∧ negativeWeightDivisor M (G ^ n) = n • negativeWeightDivisor M G ∧
      ∀ i, componentDivisor M (G ^ n) i = n • componentDivisor M G i ∧ componentDegree M (G ^ n) i = n * componentDegree M G i ∧ componentGeneratorSize M (G ^ n) i = componentGeneratorSize M G i ^ n) ∧
    (∀ G', CompatibleLocalGenerators M G' → CompatibleLocalGenerators M (G * G') ∧ negativeWeightDivisor M (G * G') = negativeWeightDivisor M G + negativeWeightDivisor M G' ∧
      ∀ i, componentDivisor M (G * G') i = componentDivisor M G i + componentDivisor M G' i ∧ componentDegree M (G * G') i = componentDegree M G i + componentDegree M G' i ∧
        componentGeneratorSize M (G * G') i = componentGeneratorSize M G i * componentGeneratorSize M G' i) ∧
    ∀ G', (∀ β, G' β ≠ 0 ∧ G' β / G β ∈ M.CoordPolynomial β ∧ G β / G' β ∈ M.CoordPolynomial β) → CompatibleLocalGenerators M G' ∧ negativeWeightDivisor M G' = negativeWeightDivisor M G ∧
      componentDivisor M G' = componentDivisor M G ∧ componentGeneratorSize M G' = componentGeneratorSize M G ∧ integralSections M G' = integralSections M G

def FrameGeneratorAndDivisorLift : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M =>
  (CompatibleLocalGenerators M (M.gen X)⁻¹ ∧ negativeWeightDivisor M (M.gen X)⁻¹ = X.K ∧
    ∀ i, componentDegree M (M.gen X)⁻¹ i = S.d i ∧ componentGeneratorSize M (M.gen X)⁻¹ i = M.v i (X.D (M.z i))) ∧
  ∀ E : Divisor2 Ω F, (∀ x, E x ≠ 0 → M.sp x ∉ S.nodeSupport2) → ∃ G, CompatibleLocalGenerators M G ∧ negativeWeightDivisor M G = E ∧ componentDivisor M G = M.push E ∧
    (∀ i, componentGeneratorSize M G i = 1) ∧ ∀ β ∈ S.nodeSupport2, G β = 1

def LocalFormula : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ (s : S.ι → Ω) (k : S.ComponentPlace → ℤ) (G : S.ComponentPlace → F),
  (∀ i, s i ≠ 0) → (∀ β ∈ S.nodeSupport2, size2 (b (s (S.other4 β).1)) - size2 (b (s β.1)) = k β * M.branchLength β) →
  (∀ β, G β = s β.1 • if β ∈ S.nodeSupport2 then M.par β ^ k β else 1) → CompatibleLocalGenerators M G ∧ negativeWeightDivisor M G = 0 ∧
    ∀ i, componentGeneratorSize M G i = b (s i) ∧ componentDegree M G i = -∑ β ∈ S.nodeSupport2 with β.1 = i, k β

def WeightedFlowSolvable : Prop := ∀ (L : Type) [Field L] (S : NodalConfiguration L) (w : S.ComponentPlace → ℚ) (e : S.ι → ℚ), S.IsConnected2 →
  (∀ β ∈ S.nodeSupport2, 0 < w β ∧ w (S.other4 β) = w β) → ∑ i, e i = 0 →
    ∃ h : S.ι → ℚ, ∀ i, ∑ β ∈ S.nodeSupport2 with β.1 = i, w β * (h β.1 - h (S.other4 β).1) = e i

def PrescribedDegreeGenerators : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ e : S.ι → ℤ, ∑ i, e i = 0 → ∃ (n : ℕ) (G : _), 0 < n ∧ CompatibleLocalGenerators M G ∧ negativeWeightDivisor M G = 0 ∧ ∀ i, componentDegree M G i = n * e i) ∧
  ∀ (e : S.ι → ℤ) (c : ℤ), 0 ≤ e → e ≠ 0 → ∃ (n₀ : ℕ) (G : _), CompatibleLocalGenerators M G ∧ negativeWeightDivisor M G = 0 ∧
    ∀ n ≥ n₀, ∀ i, c ≤ n * e i + componentDegree M G i

def IntegralPluricanonicalLifting : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ G T, CompatibleLocalGenerators M G → DegreeExceedsGenus M G T →
  riemannRochSpace2 Ω (X.K - negativeWeightDivisor M G) = ⊥ ∧ ∀ h : S.ι → F, (∀ β, h β.1 / G β ∈ componentPlaceValuationSubring M β) →
    (∀ β ∈ S.nodeSupport2, M.ev β (h β.1 / G β) = M.ev (S.other4 β) (h (S.other4 β).1 / G β)) →
      ∃ φ ∈ integralSections M G, ∀ i, M.v i (φ - h i) < componentGeneratorSize M G i

def LocalPatchingExists : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ G T, CompatibleLocalGenerators M G → DegreeExceedsGenus M G T →
  ∀ h : S.ComponentPlace → F, (∀ β, (h (S.other4 β) - h β) / G β ∈ M.CoordPolynomial β) →
    (∀ i P P', M.v i (h ⟨i, P⟩ - h ⟨i, P'⟩) ≤ componentGeneratorSize M G i) → {x : Place5 Ω F | ¬x.OrderAtLeast3 0 (h (M.sp x))}.Finite →
      ∃ φ, ∀ β, (φ - h β) / G β ∈ M.CoordPolynomial β

def RiemannRochInterpolation : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ G (n : ∀ i, Divisor2 L (S.K i)) (a : S.ComponentPlace → F),
  CompatibleLocalGenerators M G → (∀ i, 0 ≤ n i ∧ S.d i + (n i).indexWeight < componentDegree M G i) →
  (∀ β, a β / G β ∈ M.CoordPolynomial β ∧ a (S.other4 β) = a β) → ∃ φ ∈ integralSections M G,
    ∀ β : S.ComponentPlace, β.2.OrderAtLeast3 (n β.1 β.2 + S.indicatorDivisor β.1 β.2) (M.red β.1 ((φ - a β) / G β))

def SectionExistence : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, CompatibleLocalGenerators M G → ∀ β,
  ((∀ i, S.d i + 1 < componentDegree M G i) → ∃ φ ∈ integralSections M G, M.ev β (φ / G β) = 1) ∧
  ((∀ i, S.d i + 2 < componentDegree M G i) → ∃ φ ∈ integralSections M G, β.2.order3 (M.red β.1 (φ / G β)) = 1 ∧
    (β ∈ S.nodeSupport2 → (S.other4 β).2.OrderAtLeast3 2 (M.red (S.other4 β).1 (φ / G β))))

def ExistsDominatingElement : Prop := ForAllTranscendentalElements fun L Ω _ _ _ t => ∀ ψ : NormalizedPlace L t → ℝ, IsAdmissiblePlaceFunction ψ → 0 < mean2 ψ →
  ∃ a : Ω, a ≠ 0 ∧ ∀ b, 0 ≤ ψ b + size2 (b.1 a)

def HeightGrowthFacts : Prop := ForAllTranscendentalElements fun L Ω _ _ _ t => IsAdmissiblePlaceFunction (fun b : NormalizedPlace L t => size2 (max 1 (b.1 t))) ∧
  mean2 (fun b : NormalizedPlace L t => size2 (max 1 (b.1 t))) = -1 ∧
  ∀ φ : NormalizedPlace L t → ℝ≥0, (∀ b, ∃ c, c ≠ 0 ∧ φ b = b.1 c) → IsAdmissiblePlaceFunction (fun b => size2 (φ b)) →
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω, ∀ b, A.sup b.1 = φ b * max 1 (b.1 t) ^ k

def IntegralGeneratorsExist : Prop := ForAllTranscendentalElements fun L Ω _ _ _ t => ∀ (V : Type) [AddCommGroup V] [Module Ω V]
  (ν : NormalizedPlace L t → V → ℝ≥0) (W : Submodule Ω V), HasGaloisOrthonormalBasis ν W → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset V, ∀ b,
    (∀ q ∈ A, q ∈ W ∧ ν b q ≤ max 1 (b.1 t) ^ k) ∧ ∀ v ∈ W, ν b v ≤ max 1 (b.1 t) ^ k →
      ∃ c : V → Ω, (∀ q, b.1 (c q) ≤ 1) ∧ v = ∑ q ∈ A, c q • q

def HasBoundedFibers : Prop := ∀ (Ω K W : Type) [Field Ω] [Field K] [Algebra Ω K] [AddCommGroup W] [Module K W] (G : Finset W)
  (w : W), (∀ V : ValuationSubring K, (∀ a, algebraMap Ω K a ∈ V) → w ∈ unitSubmodule G V) → ∃ A : Finset Ω,
    ∀ (V : ValuationSubring K) (c : K), c ∈ V → (∀ a ∈ A, c * algebraMap Ω K a ∈ V) → c • w ∈ unitSubmodule G V

def GaloisInvarianceProperty : Prop := holdsForParameterSettings fun L Ω F _ _ _ _ _ t => ∀ (C : WeightedCopyFamily L F t) (Φ : Finset F),
  (∃ C' : WeightedCopyFamily L F t, C'.X = C.X ∧ C.N.1 ≤ C'.N.1 ∧ ∀ γ, ∀ u ∈ Φ, C'.ρ γ u = u) ∧
  ∀ (b : NormalizedPlace L t) w z, IsGaussValuation2 b.1 w z → ∃ N : FiniteIntermediateField L t, ∀ γ : Ω ≃ₐ[C.N.1] Ω, (∀ a ∈ N.1, γ a = a) →
    b.IsPullbackBy γ b → ∀ f, w (C.ρ γ f) = w f

def CofiniteOrthonormality : Prop := holdsForParameterSettings fun L Ω F _ _ _ _ _ t => ∀ (x : F) (r : ℕ) (e : Fin r → F),
  (∀ c, x ≠ algebraMap Ω F c) → LinearIndependent Ω e →
    AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => ∀ w, IsGaussValuation2 b.1 w x → IsOrthonormal2 b.1 w e

def GaloisDescentNorm : Prop := holdsForParameterSettings fun L Ω F _ _ _ _ _ t => ∀ (C : WeightedCopyFamily L F t) (N : FiniteIntermediateField L t) (ν : NormalizedPlace L t → F → ℝ≥0)
  (W : Submodule Ω F), (∀ b, HasOrthogonalBasis b.1 (ν b) W) → (∀ (γ : Ω ≃ₐ[C.N.1] Ω) b b', (∀ a ∈ N.1, γ a = a) → b.IsPullbackBy γ b' →
    ∀ φ ∈ W, C.ρ γ φ ∈ W → ν b' φ = ν b (C.ρ γ φ)) →
  AlmostEverywhereOnPlaces (fun b => ∃ w, IsGaussValuation2 b.1 w C.X.x ∧ ∀ φ ∈ W, ν b φ = w φ) → HasGaloisOrthonormalBasis ν W

def GaussComparableMembership : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ u, (∀ w, IsGaussValuation2 b w u → ∃ i, M.v i = w) →
  ∀ β, u ∈ M.CoordPolynomial β ∨ u⁻¹ ∈ M.CoordPolynomial β

def AdmissibleModelForFinset : Prop := holdsForAllPlaces fun L Ω F _ _ _ _ _ _ X b => ∀ Φ : Finset F, ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S),
  IsAdaptedModel X b M ∧ ValuationCoordinateIntegral M Φ ∧ ∀ u ∈ Φ, ∀ w, IsGaussValuation2 b w u → ∃ i, M.v i = w

def CofiniteSingleBranchModel : Prop := holdsForParameterSettings fun L Ω F _ _ _ _ _ t => ∀ (X : Frame Ω F) (Φ : Finset F),
  AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), IsAdaptedModel X b.1 M ∧ ValuationCoordinateIntegral M Φ ∧ Subsingleton S.ι ∧
    ∀ w, IsGaussValuation2 b.1 w X.x ↔ ∃ i, M.v i = w

def EtaleAtlasExists : Prop := holdsForParameterSettings fun L Ω F _ _ _ _ _ t => ∀ (X : Frame Ω F) (Φ : Finset F),
  ∃ 𝒜 : ModelFamily L F t, AdmissibleFamily2 𝒜 X Φ

def MutuallyComparable : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ t x => ∀ B, IsIntersectionPairing L t x B → ∀ D N : RationalDivisor K,
  (∀ (N' : RationalDivisor K) (s : K), s ≠ 0 → (∀ V, Over L Ω V → ∃ u, RepresentsDivisorValuation N V u ∧ RepresentsDivisorValuation N' V (s * u)) → B D N = B D N') ∧
  ∀ ψ : NormalizedPlace L t → ℝ, IsAdmissiblePlaceFunction ψ → (∀ b, ∃ c : Ω, size2 (b.1 c) = -ψ b ∧ ∀ V, IsUnitBounded b.1 V → RepresentsDivisorValuation N V (algebraMap Ω K c)) →
    B D N = mean2 ψ * B D (eval2 K t)

def ValuationClassReduction : Prop := GaloisBasis → ValuationSubringClassification
def ValuationExtensionReduction : Prop := GaloisBasis → ValuationExtensionExists4
def LocalRingsReduction : Prop := GaloisBasis → LocalRingProperties2
def BranchCentreReduction : Prop := GaloisBasis → ValuationSubringClassification → ValuationExtensionExists4 → LocalRingProperties2 → orthogonalCore
def GeneratorBasicsReduction : Prop := GaloisBasis → LocalRingProperties2 → CompatibleGeneratorBasics
def GeneratorDegreeReduction : Prop := GaloisBasis → LocalRingProperties2 → CompatibleGeneratorBasics → GeneratorDegreeFacts
def MultiplicativityReduction : Prop := GaloisBasis → LocalRingProperties2 → CompatibleGeneratorBasics → GeneratorMultiplicativity
def FrameGeneratorReduction : Prop := GaloisBasis → LocalRingProperties2 → CompatibleGeneratorBasics → FrameGeneratorAndDivisorLift
def LocalFormulaOfInputs : Prop := GaloisBasis → LocalRingProperties2 → CompatibleGeneratorBasics → LocalFormula
def FlowSolvabilityStatement : Prop := WeightedFlowSolvable
def PrescribedDegreeReduction : Prop := GaloisBasis → GeneratorMultiplicativity → LocalFormula → WeightedFlowSolvable → PrescribedDegreeGenerators
def RightInvertibleReduction : Prop := GaloisBasis → LocalRingProperties2 → CompatibleGeneratorBasics → GeneratorDegreeFacts → GeneratorMultiplicativity → IntegralPluricanonicalLifting
def LocalPatchingReduction : Prop := GaloisBasis → LocalRingProperties2 → CompatibleGeneratorBasics → IntegralPluricanonicalLifting → LocalPatchingExists
def JetApproximationReduction : Prop := GaloisBasis → LocalRingProperties2 → CompatibleGeneratorBasics → GeneratorDegreeFacts → IntegralPluricanonicalLifting → RiemannRochInterpolation
def CommonConditionReduction : Prop := GaloisBasis → LocalRingProperties2 → CompatibleGeneratorBasics → RiemannRochInterpolation → SectionExistence
def DominatingElementReduction : Prop := GaloisBasis → ExistsDominatingElement
def HeightGrowthReduction : Prop := GaloisBasis → HeightGrowthFacts
def IntegralGeneratorsReduction : Prop := GaloisBasis → HeightGrowthFacts → IntegralGeneratorsExist
def BoundedFibersStatement : Prop := HasBoundedFibers
def CompatibleDataReduction : Prop := GaloisBasis → GaloisInvarianceProperty
def CofiniteOrthonormalReduction : Prop := GaloisBasis → CofiniteOrthonormality
def AffineCriticalReduction : Prop := GaloisBasis → CofiniteOrthonormality → GaloisDescentNorm
def GaussComparableReduction : Prop := GaloisBasis → LocalRingProperties2 → GaussComparableMembership
def AdmissibleModelReduction : Prop := GaloisBasis → GaussComparableMembership → AdmissibleModelForFinset
def SingleBranchModelReduction : Prop := GaloisBasis → CofiniteOrthonormality → GaussComparableMembership → CofiniteSingleBranchModel
def AtlasReduction : Prop := GaloisBasis → GaloisInvarianceProperty → AdmissibleModelForFinset → CofiniteSingleBranchModel → EtaleAtlasExists
def IntersectionScalingReduction : Prop := GaloisBasis → ValuationSubringClassification → ExistsDominatingElement → HeightGrowthFacts → MutuallyComparable

end ExistsParameterWitness

structure ProjectiveLineToolkit : Prop where
  under : ExistsParameterWitness.ValuationSubringClassification
  rings : ExistsParameterWitness.LocalRingProperties2
  centre : ExistsParameterWitness.orthogonalCore
  one : ExistsParameterWitness.CompatibleGeneratorBasics
  deg : ExistsParameterWitness.GeneratorDegreeFacts
  mul : ExistsParameterWitness.GeneratorMultiplicativity
  invertible2 : ExistsParameterWitness.FrameGeneratorAndDivisorLift
  vertical : ExistsParameterWitness.LocalFormula
  degree_bound4 : ExistsParameterWitness.PrescribedDegreeGenerators
  map_inl3 : ExistsParameterWitness.IntegralPluricanonicalLifting
  exists_common_approximant : ExistsParameterWitness.LocalPatchingExists
  orbitBound2 : ExistsParameterWitness.RiemannRochInterpolation
  is_ample_iff_is_stable_of_nodal_cover : ExistsParameterWitness.SectionExistence
  exists_value : ExistsParameterWitness.ExistsDominatingElement
  baseData15 : ExistsParameterWitness.HeightGrowthFacts
  indexWitness : ExistsParameterWitness.IntegralGeneratorsExist
  extendByZero8 : ExistsParameterWitness.HasBoundedFibers
  orbitStable : ExistsParameterWitness.GaloisInvarianceProperty
  indexData2 : ExistsParameterWitness.CofiniteOrthonormality
  chartLift5 : ExistsParameterWitness.GaloisDescentNorm
  modelData3 : ExistsParameterWitness.GaussComparableMembership
  pairWitness : ExistsParameterWitness.AdmissibleModelForFinset
  pointWitness : ExistsParameterWitness.CofiniteSingleBranchModel
  atlas : ExistsParameterWitness.EtaleAtlasExists
  of_mutually_comparable : ExistsParameterWitness.MutuallyComparable

end ArithmeticCore.BogomolovMiyaokaYauTheory
