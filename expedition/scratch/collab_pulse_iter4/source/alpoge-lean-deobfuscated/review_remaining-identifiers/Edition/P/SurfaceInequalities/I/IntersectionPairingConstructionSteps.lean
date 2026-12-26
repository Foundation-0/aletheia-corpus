/- Reading edition
Defines generator choices, section gauges, divisor comparisons and pairing values for
function field families, then lists the chain of implication statements assembling an
intersection pairing with symmetry and degree properties.
-/

import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

section CMFieldProperties2

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype κ]

def ContainsSectionRatios (Φ : Finset F) (s : ι → F) : Prop := s ≠ 0 ∧ ∀ i j, s i / s j ∈ Φ

def branchGenerator2 {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (s : ι → F) (β : S.ComponentPlace) : F :=
  Classical.epsilon fun g => g ≠ 0 ∧ g ∈ Set.range s ∧ ∀ j, s j / g ∈ M.CoordPolynomial β

variable (Ω) in
def sectionDivisor (s : ι → F) (σ : F) : Divisor2 Ω F := principalDivisor Ω σ + poleDivisor Ω s

variable (L) in
def Good (t : Ω) (Φ : Finset F) (s : ι → F) (σ : F) : Prop := σ ≠ 0 ∧ σ ∈ riemannRochSpace2 Ω (poleDivisor Ω s) ∧ ∀ b : NormalizedPlace L t,
  ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S) (r : ℝ≥0), IsPreModel b.1 M ∧ ValuationCoordinateIntegral M Φ ∧
    ∀ i, M.v i σ = r * Finset.univ.sup fun e => M.v i (s e)

variable (L) in
def intersectionValue (t : Ω) (s' : κ → F) (s : ι → F) (σ : F) : ℝ := (sectionDivisor Ω s σ).sum (fun P k => k * negativeFirstMoment L s' t P) +
  vectorDegree (fun b : NormalizedPlace L t => sectionGauge s 1 b.1) σ * (poleDivisor Ω s').indexWeight

variable (Ω) in
def constLinearCombination (s : ι → F) (l : ι → L) : F := ∑ i, mapConstant Ω (l i) * s i

section
variable {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (b : Valuation Ω ℝ≥0)

def localIntersectionCorrection (β : S.ComponentPlace) (f f' : F) : ℝ := (∑ᶠ (x) (_ : M.Over x β), x.order3 f * size2 (b (x.val f'))) -
  size2 (M.v β.1 f') * M.normalizedReductionOrder Ω β f - if β ∈ S.nodeSupport2 then size2 (M.v (S.other4 β).1 f') * M.normalizedReductionOrder Ω (S.other4 β) f else 0

def modelIntersectionValue (G G' : S.ComponentPlace → F) (σ σ' : F) : ℝ :=
  (principalDivisor Ω σ + negativeWeightDivisor M G).sum (fun x k => k * size2 (b (x.val (σ' / G' (M.sp x))))) +
    ∑ i, size2 (M.v i σ / componentGeneratorSize M G i) * componentDegree M G' i

end

structure Sub (Ω : Type) {K : Type} [Field Ω] [Field K] [Algebra Ω K] (x : K) where
  F : Type
  [field : Field F]
  [alg : Algebra Ω F]
  [algebraFK : Algebra F K]
  [expTower : IsScalarTower Ω F K]
  [saturated_of_lift_base : IsCurveFunctionField Ω F]
  y : F
  hy : algebraMap F K y = x

attribute [instance] Sub.field Sub.alg Sub.algebraFK Sub.expTower Sub.saturated_of_lift_base

variable {K : Type} [Field K] [Algebra Ω K]

variable (L) in
def HasPairingValue (t : Ω) (x : K) (T' T : Finset K) (r : ℝ) : Prop := ∀ (C : Sub Ω x) (ι κ : Type) [Fintype ι] [Fintype κ]
  (s : ι → C.F) (s' : κ → C.F) (Φ : Finset C.F) (σ : C.F), Finset.univ.image (algebraMap C.F K ∘ s) = T →
  Finset.univ.image (algebraMap C.F K ∘ s') = T' → ContainsSectionRatios Φ s → ContainsSectionRatios Φ s' → Good L t Φ s σ →
    finrank Ω⟮C.y⟯ C.F * r = intersectionValue L t s' s σ

variable (L) in
def AgreesOnGenerators (t : Ω) (x : K) (B : RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ) : Prop :=
  ∀ T' T : Scheme2 K, HasPairingValue L t x T'.1 T.1 (B (Finsupp.single T' 1) (Finsupp.single T 1))

end CMFieldProperties2

def ForAllNonzeroFamilies (p : ∀ (L Ω F ι : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι],
    Ω → (ι → F) → Prop) : Prop :=
  holdsForParameterSettings fun L Ω F _ _ _ _ _ t => ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → p L Ω F ι t s

def StructuralData : Prop := ForAllNonzeroFamilies fun L Ω F ι _ _ _ _ _ _ t s => (∀ P : Place5 Ω F, poleDivisor Ω s P = -low s P ∧
    (∀ i, P.OrderAtLeast3 (low s P) (s i)) ∧ (∃ i, s i ≠ 0 ∧ P.order3 (s i) = low s P) ∧ (∀ b : NormalizedPlace L t, localizationAt s P b.1 ≠ 0) ∧
    IsAdmissiblePlaceFunction (fun b : NormalizedPlace L t => size2 (localizationAt s P b.1)) ∧ 0 ≤ negativeFirstMoment L s t P) ∧ 0 ≤ (poleDivisor Ω s).indexWeight ∧
  (∀ l : ι → L, constLinearCombination Ω s l ∈ riemannRochSpace2 Ω (poleDivisor Ω s)) ∧
  (∀ σ, σ ≠ 0 → (sectionDivisor Ω s σ).indexWeight = (poleDivisor Ω s).indexWeight ∧ (σ ∈ riemannRochSpace2 Ω (poleDivisor Ω s) ↔ 0 ≤ sectionDivisor Ω s σ)) ∧
  ∀ (κ : Type) [Fintype κ] (s' : κ → F), Set.range s' = Set.range s → poleDivisor Ω s' = poleDivisor Ω s ∧
    negativeFirstMoment L s' t = negativeFirstMoment L s t ∧ (∀ n (b : Valuation Ω ℝ≥0), sectionGauge s' n b = sectionGauge s n b) ∧
    ∀ Φ, (ContainsSectionRatios Φ s → ContainsSectionRatios Φ s') ∧ ∀ σ, Good L t Φ s σ → Good L t Φ s' σ

def BranchGeneratorProperties : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ (ι : Type) [Fintype ι] (s : ι → F) Φ,
  ContainsSectionRatios Φ s → ValuationCoordinateIntegral M Φ → CompatibleLocalGenerators M (branchGenerator2 M s) ∧ negativeWeightDivisor M (branchGenerator2 M s) = poleDivisor Ω s ∧
    (∀ β, branchGenerator2 M s β ∈ Set.range s ∧ ∀ j, s j / branchGenerator2 M s β ∈ M.CoordPolynomial β) ∧
    (∀ i, 0 ≤ componentDegree M (branchGenerator2 M s) i ∧ componentGeneratorSize M (branchGenerator2 M s) i = Finset.univ.sup fun e => M.v i (s e)) ∧
    ∀ x, localizationAt s x b = b (x.val (branchGenerator2 M s (M.sp x) / x.uniformizer5 ^ low s x))

def GaugeViaBranchGenerator : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ (ι : Type) [Fintype ι] (s : ι → F) Φ,
  ContainsSectionRatios Φ s → ValuationCoordinateIntegral M Φ → ∀ n : ℕ, ∀ φ ∈ riemannRochSpace2 Ω (n • poleDivisor Ω s), sectionGauge s n b φ = normalizedSectionSize M (branchGenerator2 M s ^ (n : ℤ)) φ ∧
    (φ ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ b c = sectionGauge s n b φ ∧ ∀ V, IsUnitBounded b V → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n))

def SectionGaugeProperties : Prop := ForAllNonzeroFamilies fun L Ω F ι _ _ _ _ _ _ t s => ∀ b : NormalizedPlace L t,
  (∀ l : ι → L, sectionGauge s 1 b.1 (constLinearCombination Ω s l) ≤ 1) ∧ ∀ n : ℕ, HasOrthogonalBasis b.1 (sectionGauge s n b.1) (riemannRochSpace2 Ω (n • poleDivisor Ω s)) ∧
    ∀ φ ∈ riemannRochSpace2 Ω (n • poleDivisor Ω s),
    (φ ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ b.1 c = sectionGauge s n b.1 φ ∧ ∀ V, IsUnitBounded b.1 V → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n)) ∧
    (∀ x : Place5 Ω F, b.1 (x.val (φ / x.uniformizer5 ^ (n * low s x))) ≤ sectionGauge s n b.1 φ * localizationAt s x b.1 ^ n) ∧
    ∀ Φ σ, ContainsSectionRatios Φ s → Good L t Φ s σ → sectionGauge s (n + 1) b.1 (σ * φ) = sectionGauge s 1 b.1 σ * sectionGauge s n b.1 φ

def SectionGaugeAdmissibility : Prop := ForAllNonzeroFamilies fun L Ω F ι _ _ _ _ _ _ t s => ∀ n : ℕ,
  HasGaloisOrthonormalBasis (fun b : NormalizedPlace L t => sectionGauge s n b.1) (riemannRochSpace2 Ω (n • poleDivisor Ω s))

def LocalCompatibility : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ β f f', f ≠ 0 → f' ≠ 0 →
  (∀ x, M.Over x β → x.order3 f = 0 ∨ x.order3 f' = 0) → localIntersectionCorrection M b β f f' = localIntersectionCorrection M b β f' f

def ModelIntersectionSymmetry : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ G G' σ σ', CompatibleLocalGenerators M G → CompatibleLocalGenerators M G' → σ ≠ 0 → σ' ≠ 0 →
  (∀ x, (principalDivisor Ω σ + negativeWeightDivisor M G) x = 0 ∨ (principalDivisor Ω σ' + negativeWeightDivisor M G') x = 0) → modelIntersectionValue M b G G' σ σ' = modelIntersectionValue M b G' G σ' σ

def ForAllDivisorComparisons (p : ∀ (L Ω F ι J : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype J]
    (κ : J → Type) [∀ j, Fintype (κ j)] (t : Ω) (s : ι → F) (σ : F) (s' : ∀ j, κ j → F) (m : J → ℤ) (φ : F)
    (E : Divisor2 Ω F) (c : NormalizedPlace L t → Ω), Prop) : Prop :=
  ForAllNonzeroFamilies fun L Ω F ι _ _ _ _ _ _ t s => ∀ (J : Type) [Fintype J] (κ : J → Type) [∀ j, Fintype (κ j)]
    (s' : ∀ j, κ j → F) (m : J → ℤ) (φ σ : F) (Φ : Finset F) (E : Divisor2 Ω F) (c : NormalizedPlace L t → Ω),
    ContainsSectionRatios Φ s → (∀ j, ContainsSectionRatios Φ (s' j)) → Good L t Φ s σ → φ ≠ 0 → E = principalDivisor Ω φ + ∑ j, m j • poleDivisor Ω (s' j) →
    (∀ x, E x = 0 ∨ sectionDivisor Ω s σ x = 0) → (∀ b, c b ≠ 0 ∧ ∀ V, IsUnitBounded b.1 V → ∀ a : ∀ j, κ j,
      (∀ j, s' j (a j) ≠ 0 ∧ ∀ e, s' j e / s' j (a j) ∈ V) → (c b)⁻¹ • φ / ∏ j, s' j (a j) ^ m j ∈ V) →
      p L Ω F ι J κ t s σ s' m φ E c

def LocalDivisorComparison : Prop := ForAllDivisorComparisons fun L Ω F ι J _ _ _ _ _ _ _ κ _ t s σ s' m φ E c => 0 ≤ E ∧ ∀ b : NormalizedPlace L t,
  E.sum (fun x k => k * (size2 (b.1 (x.val (σ / x.uniformizer5 ^ x.order3 σ))) - size2 (localizationAt s x b.1))) +
      size2 (b.1 (c b)) * (poleDivisor Ω s).indexWeight ≤
    (sectionDivisor Ω s σ).sum (fun x k => k * (size2 (b.1 (x.val (φ / x.uniformizer5 ^ x.order3 φ))) - ∑ j, m j * size2 (localizationAt (s' j) x b.1))) +
      size2 (sectionGauge s 1 b.1 σ) * ∑ j, m j * (poleDivisor Ω (s' j)).indexWeight

def Quantitative2 : Prop := ForAllDivisorComparisons fun L Ω F ι J _ _ _ _ _ _ _ κ _ t s σ s' m φ E c => IsAdmissiblePlaceFunction (fun b => size2 (b.1 (c b))) →
  0 ≤ E ∧ E.sum (fun x k => k * negativeFirstMoment L s t x) + mean2 (fun b => size2 (b.1 (c b))) * (poleDivisor Ω s).indexWeight ≤
    ∑ j, m j * intersectionValue L t (s' j) s σ

def FiniteHyperplaneAvoidance : Prop := ∀ (L ι : Type) [Field L] [Infinite L] [Fintype ι] (Z : Finset (ι → L)), 0 ∉ Z →
  ∃ l : ι → L, ∀ z ∈ Z, l ⬝ᵥ z ≠ 0

def GenericGrowthSectionAvoidance : Prop := ForAllNonzeroFamilies fun L Ω F ι _ _ _ _ _ _ t s => ∀ (Φ : Finset F) (Y : Finset (Place5 Ω F)), ContainsSectionRatios Φ s →
  ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → Good L t Φ s (constLinearCombination Ω s l) ∧
    ∀ y ∈ Y, sectionDivisor Ω s (constLinearCombination Ω s l) y = 0

def ExistsReducedAvoidingSection : Prop := ForAllNonzeroFamilies fun L Ω F ι _ _ _ _ _ _ t s => ∀ Z : Finset (ι → L), 0 ∉ Z →
  ∃ l, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) ∧ constLinearCombination Ω s l ≠ 0 ∧ ∀ y, sectionDivisor Ω s (constLinearCombination Ω s l) y ≤ 1

def Indep : Prop := ForAllNonzeroFamilies fun L Ω F ι _ _ _ _ _ _ t s => ∀ (κ : Type) [Fintype κ] (s' : κ → F) Φ Φ' σ σ',
  ContainsSectionRatios Φ s → ContainsSectionRatios Φ s' → ContainsSectionRatios Φ' s → ContainsSectionRatios Φ' s' → Good L t Φ s σ →
    (Good L t Φ' s' σ' → intersectionValue L t s' s σ = intersectionValue L t s s' σ') ∧ (Good L t Φ' s σ' → intersectionValue L t s' s σ = intersectionValue L t s' s σ')

def RemovePointsVolumeBound : Prop := ForAllNonzeroFamilies fun L Ω F ι _ _ _ _ _ _ t s => ∀ (n : ℕ) (Y : Finset (Place5 Ω F)),
  avgLogCovolume (fun b : NormalizedPlace L t => sectionGauge s n b.1) (riemannRochSpace2 Ω (n • poleDivisor Ω s)) ≤ n * ∑ y ∈ Y, negativeFirstMoment L s t y +
    avgLogCovolume (fun b : NormalizedPlace L t => sectionGauge s n b.1) (riemannRochSpace2 Ω (n • poleDivisor Ω s - ∑ y ∈ Y, Finsupp.single y 1))

def QuadraticSectionGaugeBound : Prop := ForAllNonzeroFamilies fun L Ω F ι _ _ _ _ _ _ t s => ∀ Φ σ, ContainsSectionRatios Φ s → Good L t Φ s σ → 0 < (poleDivisor Ω s).indexWeight →
  ∃ c : ℝ, ∀ n : ℕ, avgLogCovolume (fun b : NormalizedPlace L t => sectionGauge s n b.1) (riemannRochSpace2 Ω (n • poleDivisor Ω s)) ≤
    n ^ 2 / 2 * intersectionValue L t s s σ + c * (n + 1)

def ValuationExtensionExists3 : Prop := ∀ (F K : Type) [Field F] [Field K] (j : F →+* K) (V : ValuationSubring F),
  ∃ V' : ValuationSubring K, ∀ a, j a ∈ V' ↔ a ∈ V

def IntersectionScalingUnderExtension : Prop := holdsForParameterSettings fun L Ω F _ _ _ _ _ t => ∀ (F' : Type) [Field F'] [Algebra Ω F'] [IsCurveFunctionField Ω F']
  (j : F →ₐ[Ω] F') (y : F), Transcendental Ω y → ∃ d : ℕ, 0 < d ∧ finrank Ω⟮j y⟯ F' = d * finrank Ω⟮y⟯ F ∧
    ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → (∀ Q, ∃ P, negativeFirstMoment L (j ∘ s) t Q = negativeFirstMoment L s t P) ∧
      ∀ (κ : Type) [Fintype κ] (s' : κ → F) σ, s' ≠ 0 → σ ≠ 0 →
        intersectionValue L t (j ∘ s') (j ∘ s) (j σ) = d * intersectionValue L t s' s σ

def DirectedFunctionFieldSubmodels : Prop := ∀ (Ω K : Type) [Field Ω] [Field K] [Algebra Ω K] (x : K), FunctionFieldBase Ω x → Nonempty (Sub Ω x) ∧
  (∀ C : Sub Ω x, Transcendental Ω C.y ∧ 0 < finrank Ω⟮C.y⟯ C.F) ∧ ∀ (C₁ C₂ : Sub Ω x) (T : Finset K),
    ∃ (C : Sub Ω x) (j₁ : C₁.F →ₐ[Ω] C.F) (j₂ : C₂.F →ₐ[Ω] C.F), (∀ a ∈ T, ∃ a', algebraMap C.F K a' = a) ∧
      (∀ a, algebraMap C.F K (j₁ a) = algebraMap C₁.F K a) ∧ ∀ a, algebraMap C.F K (j₂ a) = algebraMap C₂.F K a

def TangentFrame : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ t x => ∀ T' T : Scheme2 K, ∃ r, HasPairingValue L t x T'.1 T.1 r

def EffectiveDivisorRealization : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ t x => ∀ D : RationalDivisor K, Vojta L Ω D → ∃ (n : ℕ) (m : Scheme2 K → ℤ) (φ : K),
  0 < n ∧ (∀ T, (m T : ℚ) = n * D T) ∧ φ ≠ 0 ∧ ∀ V, Over L Ω V → ∀ a : D.support → K,
    (∀ T, a T ∈ T.1.1 ∧ a T ≠ 0 ∧ ∀ e ∈ T.1.1, e / a T ∈ V) → φ / ∏ T, a T ^ m T ∈ V

def ForAllPairingForms (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (x : K),
    (RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  ForAllFieldTowers fun L Ω K _ _ _ _ _ t x => ∀ B, AgreesOnGenerators L t x B → p L Ω K t x B

def PairingSymmetric : Prop := ForAllPairingForms fun L Ω K _ _ _ _ _ t x B => ∀ D D', B D D' = B D' D

def PairingWithFiberDegree : Prop := ForAllPairingForms fun L Ω K _ _ _ _ _ t x B => ∀ (C : Sub Ω x) (ι : Type) [Fintype ι] (s : ι → C.F),
  s ≠ 0 → finrank Ω⟮C.y⟯ C.F * B (eval2 K t) (localSelection (algebraMap C.F K ∘ s)) = (poleDivisor Ω s).indexWeight

def PairingSlopeLowerBound : Prop := ForAllPairingForms fun L Ω K _ _ _ _ _ t x B => ∀ (C : Sub Ω x) (ι : Type) [Fintype ι] (s : ι → C.F),
  s ≠ 0 → ∀ a : ℝ, (∀ P, a ≤ negativeFirstMoment L s t P) → ∀ D, Vojta L Ω D → a * B (eval2 K t) D ≤ B (localSelection (algebraMap C.F K ∘ s)) D

def UniversalIntersectionPairing : Prop := ForAllPairingForms fun L Ω K _ _ _ _ _ t x B => IsIntersectionPairing L t x B

def GradedFamilyStep : Prop := GaloisBasis → StructuralData
def BranchGeneratorStep : Prop := GaloisBasis → ProjectiveLineToolkit → StructuralData → BranchGeneratorProperties
def GaugeGeneratorStep : Prop := GaloisBasis → ProjectiveLineToolkit → BranchGeneratorProperties → GaugeViaBranchGenerator
def SectionGaugeStep : Prop := GaloisBasis → ProjectiveLineToolkit → StructuralData → BranchGeneratorProperties → GaugeViaBranchGenerator → SectionGaugeProperties
def SectionGaugeAdmissibilityOfInputs : Prop := GaloisBasis → ProjectiveLineToolkit → BranchGeneratorProperties → GaugeViaBranchGenerator → SectionGaugeProperties → SectionGaugeAdmissibility
def OrbitIndexStep : Prop := GaloisBasis → LocalCompatibility
def RayReciprocityStep : Prop := GaloisBasis → ProjectiveLineToolkit → LocalCompatibility → ModelIntersectionSymmetry
def LocalComparisonStep : Prop := GaloisBasis → ProjectiveLineToolkit → StructuralData → BranchGeneratorProperties → GaugeViaBranchGenerator → ModelIntersectionSymmetry → LocalDivisorComparison
def QuantitativeBoundOfInputs : Prop := GaloisBasis → StructuralData → SectionGaugeAdmissibility → LocalDivisorComparison → Quantitative2
def AvoidHyperplanesStep : Prop := FiniteHyperplaneAvoidance
def GenericGrowthSectionOfInputs : Prop := GaloisBasis → ProjectiveLineToolkit → StructuralData → BranchGeneratorProperties → GenericGrowthSectionAvoidance
def CoordinateBoundStep : Prop := GaloisBasis → StructuralData → FiniteHyperplaneAvoidance → GenericGrowthSectionAvoidance → ExistsReducedAvoidingSection
def IndependenceOfInputs : Prop := GaloisBasis → StructuralData → SectionGaugeProperties → SectionGaugeAdmissibility → Quantitative2 → FiniteHyperplaneAvoidance → GenericGrowthSectionAvoidance → Indep
def RemovePointsStep : Prop := GaloisBasis → StructuralData → SectionGaugeProperties → SectionGaugeAdmissibility → RemovePointsVolumeBound
def VolumeAxiomsStep : Prop := GaloisBasis → StructuralData → SectionGaugeProperties → SectionGaugeAdmissibility → GenericGrowthSectionAvoidance → ExistsReducedAvoidingSection → Indep → RemovePointsVolumeBound → QuadraticSectionGaugeBound
def ValuationExtensionStep : Prop := ValuationExtensionExists3
def ExtensionScalingOfInputs : Prop := GaloisBasis → StructuralData → ValuationExtensionExists3 → IntersectionScalingUnderExtension
def SerreUniformityStep : Prop := GaloisBasis → DirectedFunctionFieldSubmodels
def TangentFrameStep : Prop := StructuralData → FiniteHyperplaneAvoidance → GenericGrowthSectionAvoidance → Indep → IntersectionScalingUnderExtension → DirectedFunctionFieldSubmodels → TangentFrame
def EffectiveRealizationStep : Prop := EffectiveDivisorRealization
def PairingSymmetryStep : Prop := FiniteHyperplaneAvoidance → GenericGrowthSectionAvoidance → Indep → DirectedFunctionFieldSubmodels → PairingSymmetric
def FiberDegreeStep : Prop := GaloisBasis → ProjectiveLineToolkit → StructuralData → FiniteHyperplaneAvoidance → GenericGrowthSectionAvoidance → PairingWithFiberDegree
def SlopeLowerBoundStep : Prop := GaloisBasis → ProjectiveLineToolkit → StructuralData → Quantitative2 → FiniteHyperplaneAvoidance → GenericGrowthSectionAvoidance → ValuationExtensionExists3 → IntersectionScalingUnderExtension → DirectedFunctionFieldSubmodels → EffectiveDivisorRealization → PairingSymmetric →
  PairingWithFiberDegree → PairingSlopeLowerBound
def IntersectionPairingOfInputs : Prop := GaloisBasis → StructuralData → SectionGaugeAdmissibility → FiniteHyperplaneAvoidance → GenericGrowthSectionAvoidance → QuadraticSectionGaugeBound → DirectedFunctionFieldSubmodels → PairingSymmetric → PairingWithFiberDegree → PairingSlopeLowerBound → UniversalIntersectionPairing

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
