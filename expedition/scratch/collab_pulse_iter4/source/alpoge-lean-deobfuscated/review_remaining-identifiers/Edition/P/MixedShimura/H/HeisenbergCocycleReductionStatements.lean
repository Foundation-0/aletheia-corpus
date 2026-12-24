/- Reading edition
Defines Heisenberg-type cocycle data for monodromy acting on mixed period coordinates,
with invariant centers, shifts and projections, and states implications from analytic
inputs to vanishing and normalisation results.
-/

import Mathlib
import P.MixedShimura.M.MonodromyRepresentationStatements
import P.MixedShimura.M.MixedSiegelJacobiWeaklySpecialFramework
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {G g r : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure HeisenbergCocycle {Γ : Type} [Group Γ] (π : Γ →* SubFamily g) (b : Γ → IsPowerProductForm g r ℚ) (c : Γ → ReducedFourVertexData r ℚ) : Prop where
  hyPolar : ∀ γ, (c γ).IsSymm
  entriesBounded_mul : ∀ γ δ, b (γ * δ) = b γ + repMatrix ℚ (π γ) * b δ
  computable_nat_mul : ∀ γ δ, c (γ * δ) = c γ + c δ + (2 : ℚ)⁻¹ • scaledBoxBudget (b γ) (repMatrix ℚ (π γ) * b δ)
def hodgeTracePairing (H : MatrixFamily g ℝ) (x y : IsPowerProductForm g r ℝ) : ℝ := (xᵀ * H * y).trace
structure MixedPeriodModel (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair G d e)) (Γ : Subgroup (SubFamily G)) (g r : ℕ) extends PeriodicAnalyticData S Γ g where
  v : Point3 G → IsPowerProductForm g r ℝ
  s₁ : Point3 G → ReducedFourVertexData r ℝ
  s₂ : Point3 G → ReducedFourVertexData r ℝ
  b : Γ → IsPowerProductForm g r ℚ
  c : Γ → ReducedFourVertexData r ℚ
  spliceComm : HeisenbergCocycle π b c
  ran : ∀ p ∈ S, matrixAnalyticOn ℝ v {p.2.1} ∧ matrixAnalyticOn ℝ s₁ {p.2.1} ∧ matrixAnalyticOn ℝ s₂ {p.2.1} ∧ (s₁ p.2.1).IsSymm ∧ (s₂ p.2.1).IsSymm
  law : ∀ γ : Γ, ∀ p ∈ S, v (act5 γ.1 p.2.1) = repMatrix ℝ (π γ) * v p.2.1 + realMatrix (b γ) ∧ s₂ (act5 γ.1 p.2.1) = s₂ p.2.1 ∧
    s₁ (act5 γ.1 p.2.1) = s₁ p.2.1 + realMatrix (c γ) + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix (b γ)) (repMatrix ℝ (π γ) * v p.2.1)
  cr : ∀ p ∈ S, ∀ z, hNoPrimeFactor ℝ v p.2.1 (I • z) = -(imagPartMatrix (pr p.2.1) * hNoPrimeFactor ℝ v p.2.1 z) ∧
    hNoPrimeFactor ℝ s₂ p.2.1 (I • z) = hNoPrimeFactor ℝ s₁ p.2.1 z - (2 : ℝ)⁻¹ • scaledBoxBudget (v p.2.1) (hNoPrimeFactor ℝ v p.2.1 z)
  tagCoordMap : ∀ β, Lift h S β → ∃ C : ℝ, ∀ u ∈ upperHalf, hodgeTracePairing (hodgeMatrix (pr (β u).2.1)) (v (β u).2.1) (v (β u).2.1) ≤ C * ackermannBound2 u ∧
    ∀ i j, |s₂ (β u).2.1 i j| ≤ C * (1 + u.im)
def Stab {Γ : Type} [Group Γ] (π : Γ →* SubFamily g) (B : Submodule ℚ (IsPowerProductForm g r ℚ)) : Prop := ∀ γ, ∀ x ∈ B, repMatrix ℚ (π γ) * x ∈ B
def IsCocycleDetecting {Γ : Type} [Group Γ] (π : Γ →* SubFamily g) (b : Γ → IsPowerProductForm g r ℚ) (B : Submodule ℚ (IsPowerProductForm g r ℚ)) : Prop :=
  ∀ μ : IsPowerProductForm g r ℚ →ₗ[ℚ] ℚ, (fun γ => μ (b γ)) ∈ coordinateAlgebra π → ∀ x ∈ B, μ x = 0
def IsHeisenbergDetecting {Γ : Type} (b : Γ → IsPowerProductForm g r ℚ) (c : Γ → ReducedFourVertexData r ℚ) (B : Submodule ℚ (IsPowerProductForm g r ℚ)) (L : Sub r) : Prop :=
  ∀ (l : ReducedFourVertexData r ℚ →ₗ[ℚ] ℚ) (μ : IsPowerProductForm g r ℚ →ₗ[ℚ] ℚ), (∀ x ∈ B, ∀ y ∈ B, l (scaledBoxBudget x y) = 0) →
    (∀ γ, l (c γ) + μ (b γ) = 0) → ∀ A ∈ L, l A = 0
structure MinimalCocycleData {Γ : Type} [Group Γ] (π : Γ →* SubFamily g) (b : Γ → IsPowerProductForm g r ℚ) (c : Γ → ReducedFourVertexData r ℚ)
    (B : Submodule ℚ (IsPowerProductForm g r ℚ)) (L : Sub r) : Prop where
  spliceComm : HeisenbergCocycle π b c
  mean : Preliminaries2 π
  diagonal_equalizer_stable : Stab π B
  mem : ∀ γ, b γ ∈ B ∧ c γ ∈ L
  subfamily_of_twisted_relation : IsCocycleDetecting π b B
  commutator_eq_two_mul : IsHeisenbergDetecting b c B L
variable {h : MvPolynomial d ℂ} {S : Set (ParameterFiberPair G d e)} {Γ : Subgroup (SubFamily G)}
structure CenteredReduction (X : MixedPeriodModel h S Γ g r) (B : Submodule ℚ (IsPowerProductForm g r ℚ)) (y : IsPowerProductForm g r ℝ) : Prop where
  diagonal_equalizer_stable : Stab X.π B
  mem : ∀ γ, X.b γ ∈ B
  subfamily_of_twisted_relation : IsCocycleDetecting X.π X.b B
  inv : ∀ γ, repMatrix ℝ (X.π γ) * y = y
  pt : ∀ p ∈ S, X.v p.2.1 - y ∈ baseChangeSubmodule ℝ B ∧ ∀ x ∈ baseChangeSubmodule ℝ B, imagPartMatrix (X.pr p.2.1) * x ∈ baseChangeSubmodule ℝ B
def PeriodModelShift (X Y : MixedPeriodModel h S Γ g r) (v₀ : IsPowerProductForm g r ℚ) : Prop := Y.toPeriodicAnalyticData = X.toPeriodicAnalyticData ∧ (∀ x, Y.v x = X.v x - realMatrix v₀ ∧
    Y.s₁ x = X.s₁ x - (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix v₀) (X.v x) ∧ Y.s₂ x = X.s₂ x) ∧
  ∀ γ, Y.b γ = X.b γ + repMatrix ℚ (X.π γ) * v₀ - v₀ ∧ Y.c γ = X.c γ + (2 : ℚ)⁻¹ • scaledBoxBudget (X.b γ) (repMatrix ℚ (X.π γ) * v₀) -
    (2 : ℚ)⁻¹ • scaledBoxBudget v₀ (X.b γ + repMatrix ℚ (X.π γ) * v₀)
structure respectsWeights (X : MixedPeriodModel h S Γ g r) (𝔫 : Lie g) (B : Submodule ℚ (IsPowerProductForm g r ℚ)) (L : Sub r) : Prop where
  mon : MinimalLieAlgebraData ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫
  degree_blockSum_ge : IsSplitGadget 𝔫 B L
  productCompatibility_holds : MinimalCocycleData X.π X.b X.c B L
  biquadratic_eval_difference_bounds : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ baseChangeSubmodule ℝ B ∧ X.s₁ p.2.1 - X.s₁ q.2.1 ∈ baseChangeSubmodule ℝ L ∧
    X.s₂ p.2.1 - X.s₂ q.2.1 ∈ baseChangeSubmodule ℝ L
  left_combined_of_linear_input : ∀ p ∈ S, (∀ x ∈ B, imagPartMatrix (X.pr p.2.1) * realMatrix x ∈ baseChangeSubmodule ℝ B ∧ scaledBoxBudget (X.v p.2.1) (realMatrix x) ∈ baseChangeSubmodule ℝ L) ∧
    ∀ a ∈ 𝔫, toR a * X.v p.2.1 ∈ baseChangeSubmodule ℝ B
end
def ForAllEmbeddedDomainCoordinates (P : ∀ {G g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (ParameterFiberPair G d e)}
    {Γ : Subgroup (SubFamily G)}, MixedPeriodModel h S Γ g r → Prop) : Prop :=
  ∀ (G g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair G d e))
    (Γ : Subgroup (SubFamily G)), IsEquivariantSheetCover h S Γ → IsConnected S → ∀ X : MixedPeriodModel h S Γ g r, P X

def BoundedDescendedSections : Prop := ∀ (m n : Type) [Fintype m] [Fintype n],
  (∀ (K : Submodule ℚ (Matrix m n ℚ)) (x : Matrix m n ℝ), x ∈ baseChangeSubmodule ℝ K ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, x.map l ∈ K) ∧
  ∀ N : Submodule ℝ (Matrix m n ℝ), (∀ μ : Matrix m n ℝ, (∀ x ∈ N, (μᵀ * x).trace = 0) → ∀ l : ℝ →ₗ[ℚ] ℚ,
    ∀ x ∈ N, ((realMatrix (μ.map l))ᵀ * x).trace = 0) → ∃ K : Submodule ℚ (Matrix m n ℚ), baseChangeSubmodule ℝ K = N
def ShiftExistsStatement : Prop := ForAllEmbeddedDomainCoordinates fun X => ∀ v₀, ∃ Y, PeriodModelShift X Y v₀
def ShiftExistsFromInputs : Prop := hOneLeJ → LiftGrowthBound → ShiftExistsStatement
def InvariantSelfAdjointProjection : Prop := ForAllEmbeddedDomainCoordinates fun {_ g r _ _ _ _ _ S _} X => ∀ K, Stab X.π K → ∃ P : IsPowerProductForm g r ℝ →ₗ[ℝ] IsPowerProductForm g r ℝ,
  (∀ x, P x ∈ baseChangeSubmodule ℝ K) ∧ (∀ x ∈ baseChangeSubmodule ℝ K, P x = x) ∧ (∀ γ x, P (repMatrix ℝ (X.π γ) * x) = repMatrix ℝ (X.π γ) * P x) ∧
    ∀ p ∈ S, ∀ x y, hodgeTracePairing (hodgeMatrix (X.pr p.2.1)) (P x) y = hodgeTracePairing (hodgeMatrix (X.pr p.2.1)) x (P y)
def InvariantProjectionFromInputs : Prop := StandardRepresentations → uniformHeightOrSubspace → tripleNormLimit → InvariantSelfAdjointProjection
def InvariantCenterExists : Prop := ForAllEmbeddedDomainCoordinates fun {_ g r _ _ _ _ _ S _} X => ∀ K, Stab X.π K → (∀ γ, X.b γ ∈ K) →
  ∃ y : IsPowerProductForm g r ℝ, (∀ γ, repMatrix ℝ (X.π γ) * y = y) ∧ ∀ p ∈ S, X.v p.2.1 - y ∈ baseChangeSubmodule ℝ K
def InvariantCenterFromInputs : Prop := hNeg → hOneLeJ → hJCube → hMeetDist → SubharmonicConstancy2 → LocalPosDefDerivativeProperty → mainStatement → InvariantSelfAdjointProjection → InvariantCenterExists
def CoboundaryModuloSubmodule : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* SubFamily g) (b : Γ → IsPowerProductForm g r ℚ) (K : Submodule ℚ (IsPowerProductForm g r ℚ)),
  Preliminaries2 π → (∀ γ δ, b (γ * δ) = b γ + repMatrix ℚ (π γ) * b δ) →
    (∀ μ : IsPowerProductForm g r ℚ →ₗ[ℚ] ℚ, (∀ x ∈ K, μ x = 0) → (fun γ => μ (b γ)) ∈ coordinateAlgebra π) →
    ∃ v₀ : IsPowerProductForm g r ℚ, ∀ γ, b γ + repMatrix ℚ (π γ) * v₀ - v₀ ∈ K
def CoordinateAlgebraTraceOrthogonality : Prop := ForAllEmbeddedDomainCoordinates fun {_ g r _ _ _ _ _ S _} X =>
  (∀ μ : IsPowerProductForm g r ℚ, (fun γ => (μᵀ * X.b γ).trace) ∈ coordinateAlgebra X.π →
    ∀ p ∈ S, ∀ q ∈ S, ((realMatrix μ)ᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0) ∧
  ∀ μ : IsPowerProductForm g r ℝ, (∀ p ∈ S, ∀ q ∈ S, (μᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0) → ∀ l : ℝ →ₗ[ℚ] ℚ,
    (fun γ => ((μ.map l)ᵀ * X.b γ).trace) ∈ coordinateAlgebra X.π
def RationalDualityFromInputs : Prop := TorsionPoints2 → MonodromyHasMeans → CoboundaryModuloSubmodule → ShiftExistsStatement → InvariantCenterExists → CoordinateAlgebraTraceOrthogonality
def DifferenceSpanStable : Prop := ForAllEmbeddedDomainCoordinates fun {_ _ _ _ _ _ _ _ S _} X =>
  ∀ x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1},
    (∀ γ, repMatrix ℝ (X.π γ) * x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1}) ∧
    ∀ p ∈ S, imagPartMatrix (X.pr p.2.1) * x ∈ Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1}
def DifferenceSpanStableFromInputs : Prop := mainStatement → ApproximationRationality → DifferenceSpanStable
def hWLe3 : Prop := ForAllEmbeddedDomainCoordinates fun X => ∃ v₀ Y B y, PeriodModelShift X Y v₀ ∧ CenteredReduction Y B y
def evalDegreeFromPairBounds : Prop := MonodromyHasMeans → BoundedDescendedSections → CoboundaryModuloSubmodule → ShiftExistsStatement → InvariantCenterExists → CoordinateAlgebraTraceOrthogonality → DifferenceSpanStable → hWLe3
def InvariantFunctionalBound : Prop := ForAllEmbeddedDomainCoordinates fun {_ g r _ _ _ _ _ S _} X => ∀ B, Stab X.π B → ∀ χ : IsPowerProductForm g r ℝ →ₗ[ℝ] ℝ,
  (∀ γ, ∀ x ∈ baseChangeSubmodule ℝ B, χ (repMatrix ℝ (X.π γ) * x) = χ x) →
    ∃ C : ℝ, ∀ p ∈ S, ∀ x ∈ baseChangeSubmodule ℝ B, χ x ^ 2 ≤ C * hodgeTracePairing (hodgeMatrix (X.pr p.2.1)) x x
def InvariantFunctionalBoundFromInputs : Prop := hOneLeJ → ApproximationRationality → InvariantSelfAdjointProjection → InvariantFunctionalBound
def HolomorphicImpliesContDiffOne : Prop := ForAllEmbeddedDomainCoordinates fun {_ g r _ _ _ _ _ S _} X => ∀ B y, CenteredReduction X B y → ∀ (l : ReducedFourVertexData r ℝ →ₗ[ℝ] ℝ) (χ : IsPowerProductForm g r ℝ →ₗ[ℝ] ℝ),
  (∀ x ∈ baseChangeSubmodule ℝ B, ∀ x' ∈ baseChangeSubmodule ℝ B, l (scaledBoxBudget x x') = 0) → (∀ γ, l (realMatrix (X.c γ) + scaledBoxBudget (realMatrix (X.b γ)) y) = χ (realMatrix (X.b γ))) →
    (∀ x ∈ baseChangeSubmodule ℝ B, χ x = 0) ∧ ∀ p ∈ S, ∀ q ∈ S, l (X.s₂ p.2.1 - X.s₂ q.2.1) = 0 ∧
      l (X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • scaledBoxBudget (X.v p.2.1 - X.v q.2.1) y) = 0
def HeisenbergVanishingFromInputs : Prop := hNeg → hOneLeJ → hJCube → LiftGrowthBound → SubharmonicConstancy2 → HarmonicRealPartSublinear → mainStatement → ApproximationRationality → InvariantFunctionalBound → HolomorphicImpliesContDiffOne
def hPowDiv2 : Prop := ForAllEmbeddedDomainCoordinates fun {_ _ _ _ _ _ _ _ S _} X => ∀ B y, CenteredReduction X B y →
  ∀ 𝔫, MinimalLieAlgebraData ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 →
    ∃ v₁ Y L, PeriodModelShift X Y v₁ ∧ respectsWeights Y 𝔫 B L ∧ ∀ γ, repMatrix ℚ (X.π γ) * v₁ = v₁
def NormalizedLiftFromInputs : Prop := MonodromyHasMeans → ApproximationRationality → BoundedDescendedSections → ShiftExistsStatement → HolomorphicImpliesContDiffOne → hPowDiv2
def BoundedDegreeAlgebraicRelations : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* SubFamily g) (b : Γ → IsPowerProductForm g r ℚ) c B L, MinimalCocycleData π b c B L →
  ∀ (l : Γ → ReducedFourVertexData r ℚ →ₗ[ℚ] ℚ) (q : Γ → IsPowerProductForm g r ℚ →ₗ[ℚ] IsPowerProductForm g r ℚ →ₗ[ℚ] ℚ) (μ : Γ → IsPowerProductForm g r ℚ →ₗ[ℚ] ℚ) (m : Γ → ℚ),
    (∀ A, (fun γ => l γ A) ∈ coordinateAlgebra π) → (∀ x y, (fun γ => q γ x y) ∈ coordinateAlgebra π) → (∀ x, (fun γ => μ γ x) ∈ coordinateAlgebra π) →
    m ∈ coordinateAlgebra π → (∀ γ, l γ (c γ) + q γ (b γ) (b γ) + μ γ (b γ) + m γ = 0) →
    ∀ γ, (∀ A ∈ L, l γ A = 0) ∧ (∀ x ∈ B, q γ x x = 0 ∧ μ γ x = 0) ∧ m γ = 0
def CountingToRelationsStep : Prop := TorsionPoints2 → FreezeCoefficientsInModule → BoundedDegreeAlgebraicRelations
def ModPSpanWitness : Prop := ∀ (g r : ℕ) (Γ : Type) [Group Γ] (π : Γ →* SubFamily g) (b : Γ → IsPowerProductForm g r ℚ) c B L, MinimalCocycleData π b c B L →
  ∀ a, IsInfinitesimallySymplectic a → InMonodromySpan π ℚ a → ∀ x ∈ B, ∀ A ∈ L, ∃ (s : Finset Γ) (t : Γ → ℚ), ∀ Y : MatrixFamily (g + r) ℚ, IsParabolicInfinitesimal Y →
    toSubmodule2 0 a x A * Y - Y * toSubmodule2 0 a x A =
      ∑ γ ∈ s, t γ • (jacobiBlockMatrix (repMatrix ℚ (π γ)) (b γ) (c γ) * Y * (jacobiBlockMatrix (repMatrix ℚ (π γ)) (b γ) (c γ))⁻¹ - Y)
def MainImplication4 : Prop := LieBlockAlgebraStatement → JacobiGroupLiftStatement → TorsionPoints2 → BoundedDegreeAlgebraicRelations → ModPSpanWitness

end MixedShimura2.AnalyticUniformization
