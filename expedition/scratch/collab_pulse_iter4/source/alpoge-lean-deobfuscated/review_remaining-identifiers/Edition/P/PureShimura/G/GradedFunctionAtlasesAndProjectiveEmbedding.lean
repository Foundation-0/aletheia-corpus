/- Reading edition
Defines graded function atlases with analytic local charts and states finiteness,
normalization, integrality and generation properties. These chain together to give a
projective embedding by homogeneous coordinates.
-/

import P.PureShimura.C.CoreStatementsAndTheirImplications
import P.PureShimura.M.ModularFormCountingAndCharts
set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt
open Matrix Complex Filter Topology Metric
open Siegel2 (NonzeroScalarProportional ex)
open Siegel2.AnalyticUniformization (upperHalf ackermannBound2 matrixAnalyticOn hNoPrimeFactor isAlgebraicOver)
open MvPolynomial

def isNondegenerate {X κ : Type} [Fintype κ] {N : ℕ} (φ : (Fin N → ℂ) → X) (f : κ → X → ℂ) : Prop :=
  Function.Injective (fderiv ℂ (fun w : Fin (N + 1) → ℂ => fun i => (1 + w 0) * f i (φ (Fin.tail w))) 0)
structure GradedFunctionAtlas (X : Type) (N : ℕ) where
  R : ℕ → Submodule ℂ (X → ℂ)
  J : ℕ → Submodule ℂ (X → ℂ)
  ι : Type
  fin : Finite ι
  K : ι → Set (Fin N → ℂ)
  O : ι → Set (Fin N → ℂ)
  G : ι → Set (Fin N → ℂ)
  π : ι → (Fin N → ℂ) → X
  l : ι → (Fin N → ℂ) → ℂ
  r : ℕ
  t : Fin r → X → ℂ
  one : 1 ∈ R 0 ∧ ∀ i, t i ∈ R 1
  top : ∀ a, IsCompact (K a) ∧ IsOpen (O a) ∧ K a ⊆ O a ∧ O a ⊆ closure (G a) ∧ ∀ p ∈ G a, l a p ≠ 0
  ext : ∀ a j, ∀ f ∈ R j, ∃ F, AnalyticOnNhd ℂ F (O a) ∧ (∀ p ∈ O a ∩ G a, F p = l a p ^ j * f (π a p)) ∧
    (f ∈ J j → ∀ p ∈ O a \ G a, F p = 0)
  cast_val_of_dvd : ∀ x, ∃ a, ∃ p ∈ K a ∩ G a, ∃ μ : ℂ, μ ≠ 0 ∧ ∀ j, ∀ f ∈ R j, f x = μ ^ j * f (π a p)
  low : ∃ ε > 0, ∀ a, ∀ p ∈ K a ∩ G a, ε ≤ ‖l a p‖ * ‖fun i => t i (π a p)‖
structure HasBoundedFrameCover (X : Type) (N : ℕ) extends GradedFunctionAtlas X N where
  φ : X → (Fin N → ℂ) → X
  ne : Nonempty X
  mul : ∀ i j, J j ≤ R j ∧ ∀ f ∈ R i, (∀ g ∈ R j, f * g ∈ R (i + j) ∧ (f * g = 0 → f = 0 ∨ g = 0)) ∧ ∀ g ∈ J j, f * g ∈ J (i + j)
  loc : ∀ x, φ x 0 = x ∧ ∀ j, ∀ f ∈ R j, AnalyticAt ℂ (fun v => f (φ x v)) 0
  pt : ∀ x, (∃ j, ∃ χ ∈ J j, χ x ≠ 0) ∧ ∃ j, ∃ f : Fin (N + 1) → X → ℂ, 0 < j ∧ (∀ i, f i ∈ R j) ∧ isNondegenerate (φ x) f
  wr : ∀ j (f : Fin (N + 1) → X → ℂ), (∀ i, f i ∈ R j) → ∃ e, ∃ w ∈ R e, ∀ x, w x ≠ 0 ↔ isNondegenerate (φ x) f

def finiteDimensionalGradedPieces : Prop := ∀ X N (A : GradedFunctionAtlas X N), ∃ C : ℕ, ∀ j, Module.Finite ℂ (A.R j) ∧ Module.finrank ℂ (A.R j) ≤ C * (j + 1) ^ N ∧
  ∀ f ∈ A.R j, ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B * ‖fun i => A.t i x‖ ^ j
def noetherNormalizationOfFunctions : Prop := ∀ (X : Type) (r : ℕ) (t : Fin r → X → ℂ), ∃ (m : ℕ) (η : Fin m → X → ℂ) (C : ℝ),
  (∀ i, η i ∈ Submodule.span ℂ (Set.range t)) ∧ (∀ x, ‖fun i => t i x‖ ≤ C * ‖fun i => η i x‖) ∧
    ∀ k (P : MvPolynomial (Fin m) ℂ), P.IsHomogeneous k → (∀ x, eval (fun i => η i x) P = 0) → P = 0
def integralityFromGrowthBound : Prop := ∀ (κ : Type) [Fintype κ] (m : ℕ) (P : Ideal (MvPolynomial κ ℂ)) (h : MvPolynomial κ ℂ) (i : Fin m → κ) (j : κ)
  (C : ℝ) (e : ℕ), P.IsPrime → h ∉ P → (∀ Q, rename i Q ∈ P → Q = 0) →
    (∀ z ∈ zeroLocus ℂ P, eval z h ≠ 0 → ‖z j‖ ≤ C * ‖z ∘ i‖ ^ e) →
    ∃ Q : Polynomial (MvPolynomial (Fin m) ℂ), Q.Monic ∧ Q.eval₂ (rename i).toRingHom (X j) ∈ P
def integralityFromSpecialSet : Prop := Siegel2.F.LevelThreeSpecialSetSpec → integralityFromGrowthBound
def coneVanishingIdealPrime : Prop := ∀ X N (A : HasBoundedFrameCover X N) (κ : Type) [Fintype κ] (b : κ → ℕ) (u : κ → X → ℂ) (c : κ) (j : ℕ) (κ' : Type) [Fintype κ']
  (i : κ' → κ), (∀ k, u k ∈ A.R (b k)) → u c ∈ A.J (b c) → 0 < j → (∀ k, b (i k) = j) →
    (∃ C : ℝ, ∀ x, ‖fun k => A.t k x‖ ^ j ≤ C * ‖fun k => u (i k) x‖) → (∀ x, u c x ≠ 0 → isNondegenerate (A.φ x) (u ∘ i)) →
    let S := {z : κ → ℂ | ∃ (s : ℂ) (x : X), z = fun k => s ^ b k * u k x}
    (vanishingIdeal ℂ S).IsPrime ∧ ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ S), z c ≠ 0 → z ∈ S
def coneIdealFromFiniteness : Prop := Siegel2.AlgebraicLocusFromLocalCharts → finiteDimensionalGradedPieces → coneVanishingIdealPrime
def stabilizes : Prop := ∀ X N (A : HasBoundedFrameCover X N), ∃ e, ∀ j, e ≤ j →
  A.R (j + 1) ≤ Submodule.span ℂ (Set.range A.t) * A.R j ∧ A.J (j + 1) ≤ Submodule.span ℂ (Set.range A.t) * A.J j
def generationFromInputs : Prop := finiteDimensionalGradedPieces → noetherNormalizationOfFunctions → integralityFromGrowthBound → coneVanishingIdealPrime → stabilizes
def projectiveEmbeddingExists : Prop := ∀ X N (A : HasBoundedFrameCover X N), ∃ (e r : ℕ) (θ : X → Fin r → ℂ) (𝒯 : Finset (Finset (Fin r))), 0 < e ∧
  (∀ j f, f ∈ A.R (e * j) ↔ ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ x, f x = eval (θ x) P) ∧
  Siegel2.F.ImportedModel Set.univ θ 𝒯 ∧ (∀ T ∈ 𝒯, ∃ i, T = {i} ∧ (fun x => θ x i) ∈ A.J e) ∧ ∀ x, isNondegenerate (A.φ x) fun i y => θ y i
def projectiveEmbeddingFromInputs : Prop := finiteDimensionalGradedPieces → coneVanishingIdealPrime → stabilizes → projectiveEmbeddingExists
def GradedAlgebraRealization : Prop := ∀ (D : Datum2) (M : ℕ) U y, 0 < M → 3 ∣ M → D.TorsionMatrixCompatibility U y → ∃ (k : ℕ) (A : GradedFunctionAtlas (D.subspaceSlice U y) (D.hFinMod U y)), 0 < k ∧
  ∀ j φ, (φ ∈ A.R j ↔ ∃ f, D.IsAutomorphicForm M (k * j) f ∧ φ = fun x => f x.1) ∧
    (φ ∈ A.J j ↔ ∃ f, D.IsAutomorphicForm M (k * j) f ∧ (∀ γ, IsAut2 D.L D.y₀ γ → BoundedEquationFamily D (k * j) (certificateBoxes D γ (k * j) f)) ∧ φ = fun x => f x.1)
def frameCoverFromInputs : Prop := AdaptedPolynomialBasis → N.BoundedFrobeniusPrime → N.domainAutomorphismProperties → N.AdaptedValuationEstimates → localSliceParametrization → F.CanonicalHeights2 → F.SpecialLieStructure → F.SubvarietyBasicProperties → F.LieDomainTransportByIsomorphism → F.FiniteTranslatesMeetingReducedSet → ProjectiveThetaImageInvariance → automorphicFormsClosure → finiteCover → SideFactorFamily → GradedAlgebraRealization
def finitenessFromInputs : Prop := F.SpecialLieStructure → automorphicFormsClosure → HasPermutationExpansion → GradedAlgebraRealization → finiteDimensionalGradedPieces → F.IndependentFormCountBound
def mainAlgebraicityFromInputs : Prop := AdaptedPolynomialBasis → N.BoundedFrobeniusPrime → N.domainAutomorphismProperties → F.CanonicalHeights2 → F.SpecialLieStructure → FunctionalTranscendence.PeriodCoordinateTopology → FunctionalTranscendence.DefiningMatrixHeightBound → FunctionalTranscendence.BoundedWronskianPowerExpansion → ProjectiveThetaImageInvariance → automorphicFormsClosure → HasPermutationExpansion → finiteCover → SideFactorFamily → boundedFormsVanishAtCusps → GradedAlgebraRealization →
  projectiveEmbeddingExists → ThetaBaseExistence

end PureShimura2.EntrywiseAnalyticAt
