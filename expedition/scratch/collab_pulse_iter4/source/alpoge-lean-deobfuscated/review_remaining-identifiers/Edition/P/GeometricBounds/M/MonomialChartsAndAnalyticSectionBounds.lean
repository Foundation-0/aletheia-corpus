/- Reading edition
Combines monomial charts, compatible weights, analytic integrability and nonzero section
estimates to obtain a field element satisfying simultaneous valuation bounds.
-/

import P.GeometricBounds.F.FiveFamiliesForConeValuationBounds
import P.GeometricBounds.L.LogFormReductionAssembly
import P.GeometricBounds.M.MonodromyAndLiftingHypotheses

noncomputable section

open Set Module ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.MilnorWood2.Cone
open ArithmeticModel
open Hyperbolic2 (ComplexVec normSq2 Dominates2)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k K n) in
abbrev BasicAtlas : Type := MonomialChartModel k (![0, 1] : Fin (0 + 2) → K) n

def RepresentsUpperLevels.HasMonomialChart (P : RepresentsUpperLevels K) (S : Set K) (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len) : Prop :=
  (∀ i, P.w i (l i) ≠ 0 ∧ ∀ j, P.w i j / P.w i (l i) ∈ S) ∧ (P.w 4 (l 4) ∈ S ∨ (P.w 4 (l 4))⁻¹ ∈ S) ∧
    P.w 3 (l 3) / P.w 2 (l 2) / ∏ i, z i ^ a i ∈ S ∧ (∏ i, z i ^ a i) / (P.w 3 (l 3) / P.w 2 (l 2)) ∈ S

def HasWeightedTransitions (A : BasicAtlas k K n) (c : ℕ) (ω : Fin A.N → K) : Prop :=
  ∀ b, ω b ≠ 0 ∧ ∀ b', (A.σ b / A.σ b') ^ c * (ω b / ω b') ∈ A.ring b'

def monomialVolumeRatio (A : BasicAtlas k K n) (a : Fin A.N → Fin n → ℕ) (b : Fin A.N) : K := A.volume3 b / supportProduct (a b) (A.z b)

def LocalMonomialModelExistence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : RepresentsUpperLevels K),
  Nonempty (ImportedModel k K) → HasTrdeg2 k K n → (∀ i, ∃ l, P.w i l ≠ 0) → (∀ l, Dominates2 k (P.w 2) (P.w 3 l)) →
  ∃ Y : ImportedModel k K, ∀ b, Algebra.FormallySmooth k (Y.chart2 b) ∧ ∀ q : PrimeSpectrum (Y.chart2 b), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len), IsMonomialChart k ![0, 1] (localizationSet (Y.chart2 b) q) z 0 ∧
      P.HasMonomialChart (localizationSet (Y.chart2 b) q) z a l

def MonomialAtlasExistence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : RepresentsUpperLevels K),
  Nonempty (ImportedModel k K) → HasTrdeg2 k K n → (∀ i, ∃ l, P.w i l ≠ 0) → (∀ l, Dominates2 k (P.w 2) (P.w 3 l)) →
    ∃ (A : BasicAtlas k K n) (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len),
      ∀ b, P.HasMonomialChart (A.ring b) (A.z b) (a b) (l b)

def CommonTransitionExponent : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : RepresentsUpperLevels K)
  (A : BasicAtlas k K n) (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len),
  (∀ b, P.HasMonomialChart (A.ring b) (A.z b) (a b) (l b)) → ∃ c, A.IsAdmissibleAtlas c ∧
    HasWeightedTransitions A c (monomialVolumeRatio A a) ∧ HasWeightedTransitions A c fun b => P.w 0 (l b 0) / P.w 1 (l b 1)

def MonomialVolumeFrame : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (z : Fin n → K) (a : Fin n → ℕ)
  (D : Fin n → Derivation k K K) (O : ValuationSubring K), (∀ i, z i ∈ O ∧ z i ≠ 0) → ∃ u : Fin n → K,
    (1 ≤ O.valuation (∏ i, z i ^ a i) → ∀ i, O.valuation (u i) = 1) ∧
      O.valuation (placeVolumeSum D u) = O.valuation (base_scale_input D z / supportProduct a z)

def AdmissibilityFromPrincipalCharts : Prop := ForAllAdaptedAtlases fun {n _ _ _} _ U _ _ T c => ∀ Λ, U.IsAdmissibleFunction Λ → (∀ γ, (T γ).ExistsRegularLift Λ) →
  U.IsAdmissibleZeta Λ (c * (n + 2))

def FiniteWeightedExponentialMass : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (T : Fin N → LocalChart3 X n)
  (θ κ : X → ℝ) (a : Fin N → Fin n → ℕ), U.IsConnectedFiniteCover → IsAdaptedChartCover U T → ContinuousOn θ U.Ω → ContinuousOn κ U.Ω →
  (∀ γ, ((T γ).HasBoundedLogDifference θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) ∧ (T γ).HasBoundedLogDifference κ fun ζ => (T γ).J ((T γ).ι ζ) / supportProduct (a γ) ζ) →
    ∀ ε > (0 : ℝ), U.mass2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤

def PrincipalWeightComparisonFacts : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (φ φ' : X → ℝ),
  (∀ (T : LocalChart3 X n) (l l' : ComplexVec n → ℂ) (e : ℤ), T.HasBoundedLogDifference φ l → T.HasBoundedLogDifference φ' l' →
    T.HasBoundedLogDifference (φ + (e : ℝ) • φ') fun ζ => l ζ * l' ζ ^ e) ∧
  (∀ (T : LocalChart3 X n) (e : ℤ), T.ExistsRegularLift 0 ∧ (T.ExistsRegularLift φ → T.ExistsRegularLift φ' → T.ExistsRegularLift (φ + (e : ℝ) • φ'))) ∧
  (∀ (N : ℕ) (T : Fin N → LocalChart3 X n), U.IsConnectedFiniteCover → IsAdaptedChartCover U T → ContinuousOn φ U.Ω → ContinuousOn φ' U.Ω →
    (∀ γ, ∃ l, (T γ).HasBoundedLogDifference φ l ∧ (T γ).HasBoundedLogDifference φ' l) → U.Le φ φ') ∧
  (U.Le φ φ' → U.boundedStepPoints φ ⊆ U.boundedStepPoints φ' ∧ (U.Vojta φ → U.Vojta φ') ∧
    (U.Le φ' φ → ∀ A : TowerConstants2 X, A.MonodromyTranslatesByGrowth U φ → A.MonodromyTranslatesByGrowth U φ'))

def EffectiveSumWithBuffer : Prop := ∀ (n e a b : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (φ φ' B : X → ℝ), U.IsConnectedFiniteCover →
  (∀ ε > (0 : ℝ), U.Vojta (φ + ε • U.α)) → (∀ ε > (0 : ℝ), U.Vojta (φ' + ε • U.α)) → U.Le 0 B →
    U.Vojta ((e : ℝ) • B - U.α) → U.Vojta ((a : ℝ) • φ + (b : ℝ) • φ' + B)

def NonzeroAdjointSection : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (y : Fin r → X → ℂ)
  (b : Fin n → Fin r) (Λ : X → ℝ), U.IsConnectedFiniteCover → (∀ i, U.IsRegularFunction (y i)) → U.Indep (y ∘ b) 1 → ContinuousOn Λ U.Ω →
    U.Vojta Λ → ∃ g ∈ U.bergmanSpaceWithPotential (Λ + (n + 1 : ℝ) • fun x => Real.log (1 + exists_lattice_matrix_factorization y x)), g ≠ 0

def AdjointSectionsInShiftedBound : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (A : TowerConstants2 X) (κ Λ : X → ℝ),
  U.IsFiniteCover → A.SectionsAbsorbedByShift U κ Λ → U.bergmanSpaceWithPotential Λ ⊆ U.boundedStepPoints (κ + Λ)

variable [Algebra k ℂ]

def weightedLogNorm (A : BasicAtlas k K n) {R : Subalgebra k K} (U : BranchedDomain (ComplexPoint R) n) (c : ℕ) (ω : Fin A.N → K) (φ : ComplexPoint R) : ℝ :=
  Real.log (normSq2 (φ.evalFamily fun b => A.σ b ^ c * ω b)) - c * U.α φ

def RepresentsUpperLevels.logOneAddNormSq (P : RepresentsUpperLevels K) {R : Subalgebra k K} (φ : ComplexPoint R) : ℝ := Real.log (1 + normSq2 (φ.evalFamily (P.w 4)))

def AtlasWeightRepresentationFacts : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n c : ℕ) (A : BasicAtlas k K n)
  (R : Subalgebra k K) (U : BranchedDomain (ComplexPoint R) n), A.IsAdmissibleAtlas c → A.AdmissibleScale R → IsGoodAnalyticModel U A.affineCoordinates3 A.D →
  (∀ ω, HasWeightedTransitions A c ω → (∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) → U.IsLogSumOfSquares (weightedLogNorm A U c ω + (c : ℝ) • U.α) ∧
    ∀ b T, A.IsSmoothFormDisk b T → T.Adapted2 U → T.HasBoundedLogDifference (weightedLogNorm A U c ω) (ComplexPoint.val (ω b) ∘ T.ι)) ∧
  ∀ b T, A.IsSmoothFormDisk b T → T.Adapted2 U → (∀ s ∈ R, DifferentiableOn ℂ (ComplexPoint.val s ∘ T.ι) T.regularLocus) ∧
    ∀ (r : ℕ) (w : Fin r → K) (s : K), s ≠ 0 → s ∈ R → s⁻¹ ∈ R → (∀ j, w j / s ∈ A.ring b) → (∃ j, s / w j ∈ A.ring b ∧
      w j ≠ 0) → T.HasBoundedLogDifference (fun φ => Real.log (normSq2 (φ.evalFamily w))) (ComplexPoint.val s ∘ T.ι)

def ForCompatibleMonomialAtlas (Q : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {R : Subalgebra k K}
    (A : BasicAtlas k K n), RepresentsUpperLevels K → (Fin A.N → Fin n → ℕ) → BranchedDomain (ComplexPoint R) n → ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n c : ℕ) (P : RepresentsUpperLevels K) (A : BasicAtlas k K n)
    (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len) (R : Subalgebra k K) (U : BranchedDomain (ComplexPoint R) n), (∀ b, P.HasMonomialChart (A.ring b) (A.z b) (a b) (l b)) →
    A.IsAdmissibleAtlas c → HasWeightedTransitions A c (monomialVolumeRatio A a) → (HasWeightedTransitions A c fun b => P.w 0 (l b 0) / P.w 1 (l b 1)) → A.AdmissibleScale R →
    (∀ i j, P.w i j ∈ R ∧ (P.w i j)⁻¹ ∈ R) → IsGoodAnalyticModel U A.affineCoordinates3 A.D → 0 < P.m → Q A P a U c

def AdaptedAnalyticChartData : Prop := ForCompatibleMonomialAtlas fun A P a U c => (∀ i, U.IsLogSumOfSquares (P.logNormSq i)) ∧ U.IsLogSumOfSquares P.logOneAddNormSq ∧
  ∃ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → LocalChart3 _ _) (integerShift ψ : _ → ℝ) (σ : _) (a₀ : _),
    U.IsNormalizedConfiguration (ComplexPoint.evalFamily ![0, 1]) ∧ WeightedChartCover U (ComplexPoint.evalFamily ![0, 1]) integerShift T σ a₀ c ∧ U.Le ψ P.ψ ∧ U.Le P.ψ ψ ∧ U.Le 0 P.θ ∧
    U.IsLogSumOfSquares ((P.m : ℝ) • ψ + (c : ℝ) • U.α) ∧ U.IsLogSumOfSquares (weightedLogNorm A U c (monomialVolumeRatio A a) + (c : ℝ) • U.α) ∧ ∀ γ,
      ((T γ).HasBoundedLogDifference P.θ fun ζ => (∏ i, ζ i ^ a (b γ) i)⁻¹) ∧
      ((T γ).HasBoundedLogDifference (weightedLogNorm A U c (monomialVolumeRatio A a)) fun ζ => (T γ).J ((T γ).ι ζ) / supportProduct (a (b γ)) ζ) ∧
      (T γ).ExistsRegularLift U.α ∧ (T γ).ExistsRegularLift ((P.m : ℝ) • ψ) ∧ (T γ).ExistsRegularLift (weightedLogNorm A U c (monomialVolumeRatio A a)) ∧
      (T γ).ExistsRegularLift P.logOneAddNormSq ∧ ∀ i, (T γ).ExistsRegularLift (P.logNormSq i)

def target (A : BasicAtlas k K n) (P : RepresentsUpperLevels K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K} (U : BranchedDomain (ComplexPoint R) n)
    (c M j e r : ℕ) : ComplexPoint R → ℝ :=
  (M : ℝ) • weightedLogNorm A U c (monomialVolumeRatio A a) - (j : ℝ) • (P.logNormSq 0 - P.logNormSq 1) - (e : ℝ) • P.logNormSq 4 + (r : ℝ) • P.logOneAddNormSq

def TargetEstimates : Prop := ForCompatibleMonomialAtlas fun {_ _} _ _ _ _ {n _} A P a U c => ∀ B : TowerConstants2 _, 0 < n → B.MonodromyTranslatesByGrowth U P.ψ →
  B.TrivialMonodromyIffZeroSlope U P.θ → U.DirectionalRigidity P.θ → (∀ ε > (0 : ℝ), U.Vojta (weightedLogNorm A U c (monomialVolumeRatio A a) - P.ψ + ε • U.α)) ∧ ∀ M j e r,
    ContinuousOn (target A P a U c M j e r) U.Ω ∧
      U.bergmanSpaceWithPotential (target A P a U c M j e r) ⊆ U.boundedStepPoints (target A P a U c (M + 1) j e r)

def ValuationBoundFromBoundedSection : Prop := ForCompatibleMonomialAtlas fun {_ K} _ _ _ _ {_ _} A P a U c => ∀ M j e r,
  (∃ h ∈ U.boundedStepPoints (target A P a U c M j e r), h ≠ 0) → ∃ f ≠ (0 : K), ∀ (O : ValuationSubring K) b,
    (∀ x ∈ A.ring b, x ∈ O) → ∀ B, 1 ≤ B → (∀ p, O.valuation (P.w 4 p) ≤ B) → ∀ l p, ∃ l',
      O.valuation (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤ O.valuation (P.w 1 l') ^ j * B ^ r * O.valuation (monomialVolumeRatio A a b) ^ M

structure ConeInputs : Prop where
  additionLawsExistIff : BoxEstimates
  point : PointwiseL2Interpolation
  smoothModelMonomial : Hyperbolic2.Log2.ExistsModelForHomogeneousFamily
  regularity5 : Hyperbolic2.ExistsDominatingTranscendenceBasisRatios
  shiftDerivation : DerivationBasisFacts
  away : PrincipalLocalizationFacts
  patchState : MonomialChartLocalization
  ScaleData : FiniteLocalizationCover
  two : JacobianRatioIntegrality
  glue : CompatibleSectionExistence
  hundred_le_lam : UniformWeightedBound
  exists_derivation_adapted_chart : GoodModelExistence
  projection : JacobianChartChange
  canonicalHeight7 : AtlasPatchesExist
  CommonForm : AtlasEtaleNormalized
  common : CommonChartDomainFacts
  hAddition3 : WeightedLocalPointwiseBound
  cover : FiniteMassFromChartIntegrals
  integral : MonomialRatioIntegrability
  limit : SectionBoundClosureExtension
  level : TowerCoverProperties
  bound : TowerBoundFromMonodromy
  thetaEstimate : ConstancyFromRootControl
  spanning2 : OrderedLevels.EllipticObstructionFromCharts
  admissible6 : OrderedLevels.SectionsAbsorbedFromCharts
  positive : TowerWeightPositivity

def LocalModelFromJacobianHypotheses : Prop := ConeInputs → LocalMonomialModelExistence
def AtlasFromLocalMonomialModel : Prop := ConeInputs → LocalMonomialModelExistence → MonomialAtlasExistence
def TransitionsFromJacobianHypotheses : Prop := ConeInputs → CommonTransitionExponent
def PrincipalFactsFromJacobianHypotheses : Prop := ConeInputs → PrincipalWeightComparisonFacts
def AdmissibilityFromPrincipalFacts : Prop := ConeInputs → PrincipalWeightComparisonFacts → AdmissibilityFromPrincipalCharts
def FiniteMassFromJacobianHypotheses : Prop := ConeInputs → FiniteWeightedExponentialMass
def EffectiveSumFromJacobianHypotheses : Prop := ConeInputs → EffectiveSumWithBuffer
def AdjointFromJacobianHypotheses : Prop := ConeInputs → NonzeroAdjointSection
def ShiftedBoundFromJacobianHypotheses : Prop := ConeInputs → AdjointSectionsInShiftedBound
def AtlasWeightsFromJacobianHypotheses : Prop := ConeInputs → AtlasWeightRepresentationFacts
def AnalyticChartsFromAtlasWeights : Prop := ConeInputs → PrincipalWeightComparisonFacts → AtlasWeightRepresentationFacts → AdaptedAnalyticChartData
def TargetBoundsFromAnalyticCharts : Prop := ConeInputs → PrincipalWeightComparisonFacts → AdmissibilityFromPrincipalCharts → FiniteWeightedExponentialMass → AdjointSectionsInShiftedBound → AdaptedAnalyticChartData → TargetEstimates
def ValuationBoundFromAnalyticCharts : Prop := ConeInputs → AdaptedAnalyticChartData → ValuationBoundFromBoundedSection
def FormBoundFromAtlasAndSections : Prop := ConeInputs → MonomialAtlasExistence → CommonTransitionExponent → MonomialVolumeFrame → EffectiveSumWithBuffer → NonzeroAdjointSection → TargetEstimates →
  ValuationBoundFromBoundedSection → WeightedFormValuationBound
def FormBoundTransfer : Prop := WeightedFormValuationBound → SystemBoundFromWeightedForms

theorem form_bound_of_jacobian_hypotheses (loc : LocalModelFromJacobianHypotheses) (atlas : AtlasFromLocalMonomialModel) (cocycles : TransitionsFromJacobianHypotheses) (frame : MonomialVolumeFrame)
    (principal : PrincipalFactsFromJacobianHypotheses) (exact : AdmissibilityFromPrincipalFacts) (finite : FiniteMassFromJacobianHypotheses) (sum : EffectiveSumFromJacobianHypotheses)
    (adjoint : AdjointFromJacobianHypotheses) (base : ShiftedBoundFromJacobianHypotheses) (weights : AtlasWeightsFromJacobianHypotheses) (canonicalHeight7 : AnalyticChartsFromAtlasWeights)
    (bounds2 : TargetBoundsFromAnalyticCharts) (form : ValuationBoundFromAnalyticCharts) (forms2 : FormBoundFromAtlasAndSections) (h : ConeInputs) : WeightedFormValuationBound :=
  have hd := canonicalHeight7 h (principal h) (weights h)
  forms2 h (atlas h (loc h)) (cocycles h) frame (sum h) (adjoint h)
    (bounds2 h (principal h) (exact h (principal h)) (finite h) (base h) hd) (form h hd)

end ArithmeticCore.MilnorWood2.Cone
