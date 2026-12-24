/- Reading edition
Defines the analytic and arithmetic axioms for period domains, including coordinate
topology, holomorphy, Poincaré series, closed set criteria and transcendence bounds,
together with implications linking them.
-/

import P.PureShimura.L.LieDomainGeometryAndGaloisHypotheses
import P.PureShimura.A.AutomorphicFormGrowthInputs
import P.PureShimura.L.LieLatticeHodgeSpecifications
import P.AdditionalResults.A.AbstractPoincareSeriesBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasLocalProductExpansion
open Matrix Complex MvPolynomial
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix blockMinGram Control)

section
variable (D : Datum2)
def AutomorphyHypothesis (Γ : Subgroup (IntGL D.n)) (k : ℕ) (f : Vec2 D.n ℝ → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ y ∈ D.X, f (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * f y
def adjugateTracePairing (Γ : Subgroup (IntGL D.n)) : Set (Vec2 D.n ℝ → ℂ) := {f | ∃ k, D.IsHolomorphicAtIdentity f ∧ AutomorphyHypothesis D Γ k f ∧ Control D k f}
def IntegralOverCoordinates (M : ℕ) (Λ : Subgroup (IntGL D.n)) : Prop := Λ ≤ D.level2 M ∧ (Λ.subgroupOf (D.level2 M)).FiniteIndex
def LaurentPoly (M : ℕ) {κ : Type} (θ : Vec2 D.n ℝ → κ → ℂ) (k : ℕ) : Prop := 0 < k ∧ ∀ j f, D.IsAutomorphicForm M (k * j) f ↔
  ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P
def parameterFiber (B₀ : Frame2 D.L D.y₀) (y : Vec2 D.n ℝ) : Matrix (Fin D.n) (Fin (complexDimension2 D.L D.y₀)) ℂ := D.e2 (D.co D.y₀ y) * of B₀
end
def weightedScalingOrbit {A κ : Type} (b : κ → ℕ) (u : A → κ → ℂ) (S : Set A) : Set (κ → ℂ) :=
  {x | ∃ s : ℂ, s ≠ 0 ∧ ∃ y ∈ S, ∀ i, x i = s ^ b i * u y i}
def TaggedMatrixRank {κ : Type} (S : Set (κ → ℂ)) (n : ℕ) : Prop := ∀ q : Fin (n + 1) → MvPolynomial κ ℂ,
  ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ S
def ForAllBases (P : ∀ (D : Datum2) (_ : ℕ) (κ : Type) [Fintype κ], (Vec2 D.n ℝ → κ → ℂ) → Finset (Finset κ) → Prop) : Prop :=
  ∀ (D : Datum2) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ 𝒯

def LocalStructureStatement : Prop := ∀ D : Datum2, ∃ (B₀ : Frame2 D.L D.y₀) (T : Frame2 D.L D.y₀ → Vec2 D.n ℂ) (d : Frame2 D.L D.y₀ → ℂ) (c : ℝ), 0 < c ∧
  (∀ F, AnalyticAt ℂ d F ∧ (d F ≠ 0 → AnalyticAt ℂ T F)) ∧
  (∃ C : Matrix (Fin (complexDimension2 D.L D.y₀)) (Fin D.n) ℂ, ∀ F, d F = (C * of F).det) ∧ ∀ y ∈ D.X, IsAdaptedFrame2 D.L D.y₀ y (parameterFiber D B₀ y) ∧
    IsAdaptedFrame2 D.L D.y₀ y (D.bracket2 y * of B₀ :) ∧ ‖d (D.bracket2 y * of B₀ :)‖ * blockMinGram D y = 1 ∧
    ‖((parameterFiber D B₀ y)ᴴ * killingMatrix2 D.L ℂ * parameterFiber D B₀ y).det‖ = c * blockMinGram D y ∧ (∀ g : SquareMatrix D.n ℂ, d (g * parameterFiber D B₀ y :) = D.idx5 g y) ∧
    ∀ F, IsAdaptedFrame2 D.L D.y₀ y F → T F = D.co D.y₀ y ∧ ∃ u : Matrix _ _ ℂ, u.det ≠ 0 ∧ of F = parameterFiber D B₀ y * u ∧ d F = u.det
def FrameBoundImplication : Prop := Lie.Comparison2 → Lie.PeriodDomainCompatibility → LocalStructureStatement
def PeriodCoordinateTopology : Prop := ∀ D : Datum2, ContinuousOn (D.co D.y₀) D.X ∧ Bornology.IsBounded (D.co D.y₀ '' D.X) ∧ IsClosed D.X ∧
  (∃ O, IsOpen O ∧ D.co D.y₀ '' D.X = O ∩ LinearMap.range (D.pm D.y₀).mulVecLin) ∧
  ∃ ψ : Vec2 D.n ℂ → Vec2 D.n ℝ, ContinuousOn ψ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, ψ (D.co D.y₀ y) = y
def PeriodTopologyImplication : Prop := Lie.Comparison2 → Lie.PeriodDomainCompatibility → LocalStructureStatement → PeriodCoordinateTopology
def HolomorphicFunctionAxioms : Prop := ∀ D : Datum2, (∀ g, D.IsHolomorphicAtIdentity (D.idx5 g)) ∧ (∀ f, D.IsHolomorphicAtIdentity f → ContinuousOn f D.X ∧
    (∃ φ, AnalyticOnNhd ℂ φ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, f y = φ (D.co D.y₀ y)) ∧
    ∀ γ, IsAut2 D.L D.y₀ γ → D.IsHolomorphicAtIdentity fun y => f (act2 γ y)) ∧
  ∀ (ι : Type) (f : ι → Vec2 D.n ℝ → ℂ), (∀ i, D.IsHolomorphicAtIdentity (f i)) →
    (∀ R : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ y ∈ D.X, 1 + ‖y‖ ≤ R → ‖f i y‖ ≤ u i) → D.IsHolomorphicAtIdentity fun y => ∑' i, f i y
def HolomorphicAxiomsImplication : Prop := LocalStructureStatement → PeriodCoordinateTopology → HolomorphicFunctionAxioms
def LocalWeakSpecialCharts : Prop := ForAllBases fun D _ _ _ θ _ => ∀ U y, D.TorsionMatrixCompatibility U y → ∃ (r : ℝ) (Φ : (Fin (D.hFinMod U y) → ℂ) → Vec2 D.n ℝ), 0 < r ∧
  Φ 0 = y ∧ (∀ w ∈ Metric.ball 0 r, Φ w ∈ D.subspaceSlice U y) ∧
  (∀ f, D.IsHolomorphicAtIdentity f → DifferentiableOn ℂ (fun w => f (Φ w)) (Metric.ball 0 r)) ∧ ∀ s : ℂ, s ≠ 0 →
    Function.Injective (fderiv ℂ (fun w : Fin (D.hFinMod U y + 1) → ℂ => (s + w 0) • θ (Φ (Fin.tail w))) 0)
def LocalChartsImplication : Prop := Lie.Comparison2 → Lie.PeriodDomainCompatibility → F.SpecialLieStructure → LocalStructureStatement → PeriodCoordinateTopology → LocalWeakSpecialCharts

def NumericalBounds : Prop := ∀ D : Datum2, (∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, 1 ≤ C * blockMinGram D y * (1 + ‖y‖) ^ k) ∧ ∀ Γ ≤ D.level2 1,
  Siegel4.HasPermutationExpansion.transformedPolynomial2 D.X (fun γ : Γ => act2 γ.1) (fun γ => D.idx5 (domainActionMatrix D γ.1)) (fun y => √(blockMinGram D y)) fun y => 1 + ‖y‖
def GrowthBoundImplication : Prop := F.CanonicalHeights2 → EntrywiseAnalyticAt.ProjectiveThetaImageInvariance → LocalStructureStatement → NumericalBounds
def tensorEval (D : Datum2) (Γ : Subgroup (IntGL D.n)) (k : ℕ) (h : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) : ℂ :=
  ∑' γ : Γ, h (act2 γ.1 y) / D.idx5 (domainActionMatrix D γ.1) y ^ k
def PoincareSeriesConvergence : Prop := ∀ D : Datum2, ∀ Γ ≤ D.level2 1, (∀ h ∈ D.polynomialGrowthFunctions, ∀ᶠ k in Filter.atTop, tensorEval D Γ k h ∈ D.polynomialGrowthFunctions ∧
    AutomorphyHypothesis D Γ k (tensorEval D Γ k h) ∧ Control D k (tensorEval D Γ k h) ∧
      ∀ y ∈ D.X, Summable fun γ : Γ => h (act2 γ.1 y) / D.idx5 (domainActionMatrix D γ.1) y ^ k) ∧
  ∀ p ∈ D.X, ∃ Q ∈ D.polynomialGrowthFunctions, ∃ e : ℕ, 0 < e ∧ ∀ h ∈ D.polynomialGrowthFunctions, h * Q ∈ D.polynomialGrowthFunctions ∧
    (h p ≠ 0 → ∀ᶠ m in Filter.atTop, tensorEval D Γ (e * m) (h * Q) p ≠ 0)
def PoincareSeriesImplication : Prop := F.CanonicalHeights2 → PeriodCoordinateTopology → HolomorphicFunctionAxioms → NumericalBounds → PoincareSeriesConvergence
def AutomorphicClosedSetCriterion : Prop := ∀ D : Datum2, ∀ Γ ≤ D.level2 1, adjugateTracePairing D Γ ⊆ D.polynomialGrowthFunctions ∧
  (∀ W, Siegel2.F.Closed2 D.X (adjugateTracePairing D Γ) W ↔ Siegel2.F.Closed2 D.X D.polynomialGrowthFunctions W ∧ orbitSet Γ W = W) ∧
  ∀ y ∈ D.X, ∀ T ⊆ D.X, T.Finite → y ∉ orbitSet Γ T → ∃ f ∈ adjugateTracePairing D Γ, f y ≠ 0 ∧ ∀ t ∈ T, f t = 0
def ClosedSetReduction : Prop := F.CanonicalHeights2 → PeriodCoordinateTopology → HolomorphicFunctionAxioms → NumericalBounds → AutomorphicClosedSetCriterion
def ClosedCriterionImplication : Prop := F.CanonicalHeights2 → AutomorphicClosedSetCriterion → CharacterizationStatement
def AnalyticFrameCoordinates : Prop := ∀ D : Datum2, ∀ Γ ≤ D.level2 1, ∀ W, Closed2 D.L D.y₀ Γ W ↔ Siegel2.F.Closed2 D.X (adjugateTracePairing D Γ) W
def AnalyticClosedComparisonImplication : Prop := F.CanonicalHeights2 → LocalStructureStatement → HolomorphicFunctionAxioms → AnalyticFrameCoordinates

def LocalLogApproximationAndSeparation : Prop := ForAllBases fun D M _ _ θ 𝒯 => ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧ ∀ T ∈ 𝒯, ∀ y ∈ D.X,
  ε * ‖θ y‖ ^ T.card ≤ ‖∏ i ∈ T, θ y i‖ → y ∈ orbitSet (D.level2 M) K
def ImpliesLocalLogApproximation : Prop := PeriodCoordinateTopology → LocalLogApproximationAndSeparation
def WeakSpecialTranscendenceBound : Prop := ForAllThetaBases fun D _ _ _ θ => ∀ U y, D.TorsionMatrixCompatibility U y → TaggedMatrixRank (weightedScalingOrbit (fun _ => 1) θ (D.subspaceSlice U y)) (D.hFinMod U y + 1)
def TranscendenceBoundImplication : Prop := Siegel2.F.AdjointPairs → Siegel2.F.OperatorAnticommutators → Siegel2.F.ModelDimensionFormula → F.SpecialLieStructure → ThetaAlgebraicityFromTorsion → WeakSpecialTranscendenceBound
def AlgebraicRelationProperty : Prop := ForAllThetaBases fun D M κ _ θ => ∀ k b Λ, ∀ u ∈ D.polynomialGrowthFunctions, LaurentPoly D M θ k → IntegralOverCoordinates D M Λ → AutomorphyHypothesis D Λ (k * b) u →
  ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧ ∀ s : ℂ, ∀ y ∈ D.X, (P.map (eval (s • θ y))).eval (s ^ b * u y) = 0
def IntegralityOverThetaRing : Prop := F.CanonicalHeights2 → HolomorphicFunctionAxioms → NumericalBounds → AlgebraicRelationProperty
def IntegralExtensionPreservesRank : Prop := ∀ (κ : Type) [Fintype κ] (S : Set (κ ⊕ Unit → ℂ)) (n : ℕ) (P : Polynomial (MvPolynomial κ ℂ)),
  (vanishingIdeal ℂ S).IsPrime → P.Monic → (∀ x ∈ S, (P.map (eval (x ∘ Sum.inl))).eval (x (.inr ())) = 0) →
    TaggedMatrixRank ((· ∘ Sum.inl) '' S) n → TaggedMatrixRank S n
def ComponentBoundsTransfer : Prop := ∀ D : Datum2, (∀ M, 0 < M → IntegralOverCoordinates D 1 (D.level2 M)) ∧ ∀ Γ, IsArithmeticSubgroup D.L D.y₀ Γ → Γ ≤ D.level2 1 ∧
  ∃ Λ ≤ Γ, IntegralOverCoordinates D 1 Λ ∧ IntegralOverCoordinates D 3 Λ ∧ ∀ γ ∈ D.level2 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
def TransferFromEqualityExpansion : Prop := F.CanonicalHeights2 → ComponentBoundsTransfer
def boundedRepresentatives : Prop := ForAllBases fun D M _ _ θ 𝒯 => ∀ k b Λ U y, ∀ u ∈ D.polynomialGrowthFunctions, LaurentPoly D M θ k → IntegralOverCoordinates D M Λ → AutomorphyHypothesis D Λ (k * b) u → D.TorsionMatrixCompatibility U y →
  let A := weightedScalingOrbit (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) (D.subspaceSlice U y)
  ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), x ∘ Sum.inl ≠ 0 → (∃ T ∈ 𝒯, ∏ i ∈ T, x (.inl i) ≠ 0) → x ∈ A
def BoundedRepresentativesImplication : Prop := Siegel2.AlgebraicLocusFromLocalCharts → F.CanonicalHeights2 → F.SpecialLieStructure → F.SubvarietyBasicProperties → F.LocalFinitenessAndTranslateLifting → ComponentBoundsTransfer → PeriodCoordinateTopology → HolomorphicFunctionAxioms → NumericalBounds → LocalWeakSpecialCharts → LocalLogApproximationAndSeparation → WeakSpecialTranscendenceBound → AlgebraicRelationProperty → IntegralExtensionPreservesRank → boundedRepresentatives
def HomogeneousHeightComparison : Prop := ForAllThetaBases fun D M _ _ _ => ∀ Λ U y, IntegralOverCoordinates D M Λ → D.TorsionMatrixCompatibility U y →
  Siegel2.F.Subvariety2 D.X (adjugateTracePairing D Λ) (orbitSet Λ (D.subspaceSlice U y))
def HomogeneousComparisonImplication : Prop := F.CanonicalHeights2 → F.SpecialLieStructure → NumericalBounds → AutomorphicClosedSetCriterion → boundedRepresentatives → HomogeneousHeightComparison
def HoldsForArithmeticSubgroups : Prop := ∀ (n : ℕ) (L : LieLattice2 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ periodPoints2 L →
  IsArithmeticSubgroup L J₀ Γ → FinitenessConditions L J₀ Γ
def mixedShimuraReduction : Prop := Siegel2.F.hNPos4 → Siegel2.F.ApproximateQuadraticFormPrinciple → Siegel2.F.QuotientByGroupTransfer → Siegel2.F.ModelDimensionFormula → Siegel2.F.BinaryPolynomial2 → F.CanonicalHeights2 → F.SpecialLieStructure → F.LieDomainTransportByIsomorphism → ThetaAlgebraicityFromTorsion → CharacterizationStatement → ComponentBoundsTransfer → HolomorphicFunctionAxioms →
  AutomorphicClosedSetCriterion → AnalyticFrameCoordinates → HomogeneousHeightComparison → (ThetaBaseExistence → HoldsForArithmeticSubgroups) ∧ ProjectiveTransfer

end PureShimura2.HasLocalProductExpansion
