/- Reading edition
Defines effective statements transferring vanishing relations and index conditions from
complex points to algebraic model points, producing bounded defining polynomials, diagonal
restrictions containing a chosen point, and bounded generators of general-position fields.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.Siegel.G.GaloisTorsionFieldStatements
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def SmallRelationTransfer : Prop := ∀ m : ℕ, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧
  ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Y Z : ℕ) (T : σ → L) ξ ev N,
  ImportedModel S X Z T ξ ev N → 2 ≤ Y → X ≤ Y → Y ^ c ≤ Z → ∀ f : MvPolynomial (Fin m) ℤ, HasPermutationExpansion f Y (2 ^ Y) →
    MvPolynomial.aeval S f = 0 → MvPolynomial.aeval ξ f = 0
def IndexRelationTransfer : Prop := ∀ g M m : ℕ, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → M ^ (2 * g) ≤ R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 2 R₀ ∧
  ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N
  (I : BoundedIndexData g M m) t, ImportedModel S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z → Is I X S t → Is I X ξ t
def BoundedDefiningPolynomialsExist : Prop := ∀ n q : ℕ, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → n ≤ R₀ → q ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (b : κ → L) (N : κ → ℕ) (e : κ → ℕ) (Y : ℕ), Fintype.card κ ≤ q → 2 ≤ Y →
  (∀ k, 0 < N k ∧ diagonalEqualizer T (N k * T 0 ^ e k * b k) Y (2 ^ Y) ∧ FrobeniusProjectiveFiltration.indexWeight T (b k) ≤ Y) →
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ) (Q : AnalyticUniformization.DefiningMatrices (Option (Fin n)) κ), ¬ MvPolynomial.X 0 ∣ J ∧
    HasPermutationExpansion J (Y ^ c) (2 ^ Y ^ c) ∧ Q.h = complexify2 (shiftedRenamedPoly J) ^ (a + 1) ∧ (∀ k, (Q.P k).natDegree ≤ Y) ∧
    (∀ (φ : integralClosureSubring T →+* ℂ) k (y : ℂ), N k * val φ (T 0) ^ e k * y = val φ (N k * T 0 ^ e k * b k) →
      AnalyticUniformization.polyEvalAt (Q.P k) (netParams fun i => val φ (T i)) y = 0) ∧
    ∀ (σ : L ≃ₐ[baseKernel T] L) k, σ (b k) ≠ b k → ∃ x ∈ integralClosureSubring T, ∃ i : ℕ, (σ (b k) - b k) * x = (T 0 * intPolyEval T J) ^ i
def DiagonalRestrictionPointExists : Prop := ∀ g M m n, logT g M → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → GrowthBounds.HeightAlternativeHypotheses g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 4 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : BoundedIndexData g M m) c₀ t τ τ' S X Z
  (T : Fin (n + 1) → L) ξ ev N, GaussianFiltrationData I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ,
    RestrictsWithDiagonal I c₀ T ξ (X ^ c) J 𝒮 Γ ρ ∧ ∃ p ∈ 𝒮, p.1 = netParams (fun i => val ev (T i)) ∧ zilber_pink_main p.2 = τ ∧ symTrueBlock p.2 = τ' ∧ p.2.2 = S
def LiftedSourceBounds : Prop := ∀ g M m n, logT g M → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → GrowthBounds.HeightAlternativeHypotheses g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 5 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : BoundedIndexData g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N Y J 𝒮 Γ ρ,
  ImportedModel (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → RestrictsWithDiagonal I c₀ T ξ Y J 𝒮 Γ ρ → HasSubalgebraBound c Y 𝒮
def GeneralPositionBoundedGenerators : Prop := ∀ g M m n, 16 ∣ M → 0 < M → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : BoundedIndexData g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPosition2 g L), ImportedModel (F := ℂ) S X Z T ξ ev N → 2 ≤ X → Odd l → G.withinBounds I c₀ l ξ →
  (∀ k, G.ζ k ∈ integralHull T) ∧ (∀ a, 2 ^ g * N * G.U a ∈ integralHull T ∧ 2 ^ g * N * G.U' a ∈ integralHull T) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → L), Fintype.card κ ≤ (X + l) ^ c ∧
    G.K T ξ = IntermediateField.adjoin (baseKernel T) (Set.range x) ∧ ∀ i, diagonalEqualizer T (x i) (X ^ c) (2 ^ X ^ c)
def FiniteDegreeBound : Prop := ∀ g M m n, logT g M → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → GrowthBounds.HeightAlternativeHypotheses g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : BoundedIndexData g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPosition2 g L), ImportedModel (F := ℂ) S X Z T ξ ev N → 2 ≤ X → 0 < l → G.withinBounds I c₀ l ξ →
  FiniteDimensional (baseKernel T) (G.K T ξ) ∧ Module.finrank (baseKernel T) (G.K T ξ) ≤ (X + l) ^ c

end Siegel2.uniformHeightOrSubspace
