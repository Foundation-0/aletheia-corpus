/- Reading edition
Formulates reductions from local normalization and Witt certificates to bounded polynomial
relations, logarithmic Jacobian estimates, and specialization height bounds.
-/

import P.Arithmetic.L.LogFormSpecializationHeightBound
import P.Arithmetic.W.WittRelationsAndNumberFieldDescentPart2
import P.Vojta.L.LogFormChartsAndHeightApplicationsPart2
import P.Arithmetic.F.FrameReductionForTangentHeightsPart2

noncomputable section
namespace ArithmeticCore.GridBoundary
open AuxiliaryTheory MvPolynomial NumberField Height Module StatementData V V.AuxiliaryTower
open ArithmeticCore.UniformSelection.Core (ImportedModel)

def SmallHeightIntegerExistence : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ),
  finrank ℚ F = d → 0 < A → (Function.support n).Finite →
  (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ ht (u : F) ≤ C * (1 + ∑ᶠ w, n w + Real.log |(discr F : ℝ)|) ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A
def SmallUnitReduction : Prop := NumberFieldApproximationBounds → finitePlaceNormPowerStatement → SmallHeightIntegerExistence

def BoundedTowerNormalization : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B)
  (l D c W A : ℕ), 0 < A → ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B), finrank ℚ F = d → (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → FrameExponentData Φ B s) (b' : FinitePlace F → FrameExponentData Φ B s),
      (∀ j, ht (u j : F) ≤ C * (1 + ∑ f, logHeight₁ (v f) + Real.log |(discr F : ℝ)|)) ∧
      (∀ w, (a' w).Admissible3 l c W A ∧ ∀ i, w ((a' w).expTower 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).Admissible3 l c W A ∧ ∀ i, w ((b' w).expTower 𝓜 v u i) ≤ 1) ∧
      l * placeLogSum (fun β => (v (𝓜.twistedBlock β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + 1) ≤
        negativeLocalLogSum (fun κ : FrameExponentData Φ B s => κ.evalFrameMonomial 𝓜 l D v u) a' b'
def TowerNormalizationFromLocalBounds : Prop :=
  selectedPlaceHeightBound → finitePlaceNormPowerStatement → SmallHeightIntegerExistence → localTowerNormalizationStatement → natCastAndInverseHeightBound → BoundedTowerNormalization

def TowerLogSumRelationBound : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    ModelRelationsHold 𝓜 I → HasCoordinateWitnesses 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e M : ℕ,
    ∀ (𝒞 : Set (FrameExponentData Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite → StageSizeCondition 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → FrameExponentData Φ B s) (b : FinitePlace F → FrameExponentData Φ B s),
          1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C' * J → VanishesOnIdeal I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → evaluationHom2 c t 𝓜.dl ≠ 0 → evalCoeffPoly c t ϑ 𝓜.W = 0 →
          (∀ f, evaluationHom2 c t 𝓜.dl * v f = evalCoeffPoly c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).expTower 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).expTower 𝓜 v u i) ≤ 1) →
          d * J + M * Real.log |(discr F : ℝ)| ≤ negativeLocalLogSum (fun κ : FrameExponentData Φ B s => κ.evalFrameMonomial 𝓜 l D v u) a b →
          HasBoundedRelation e (r * J) t
def TowerRelationFromWittCertificates : Prop :=
  WittConstruction.FamilyEliminationBounds → Auxiliary11 → selectedPlaceHeightBound → (RelationBoundFromWittCertificate fun _ _ _ => True) → TowerLogSumRelationBound

def ModelPlaceLogSumRelationBound : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → ModelRelationsHold 𝓜 I → HasCoordinateWitnesses 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e M : ℕ, ∀ d : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 ≤ ρ * J →
          VanishesOnIdeal I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          evaluationHom2 c t 𝓜.dl ≠ 0 → evalCoeffPoly c t ϑ 𝓜.W = 0 → (∀ f, evaluationHom2 c t 𝓜.dl * v f = evalCoeffPoly c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J + M * Real.log |(discr F : ℝ)| ≤
            placeLogSum (fun β => (v (𝓜.twistedBlock β))⁻¹) (fun β i => v (𝓜.fr β i)) a b → HasBoundedRelation e (r * J) t
def ModelRelationFromTowerBounds : Prop :=
  uniformTowerWittPolynomialStatement → TowerLogSumRelationBound → boundedTowerDataFiniteStatement → BoundedTowerNormalization → SmallHeight.PlaceLogJacobianBound → ModelPlaceLogSumRelationBound

def FrameLogJacobianRelationBound : Prop := ∀ (X : DerivationFrame), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, logJacobianDet X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e M : ℕ,
      ∀ d : ℕ, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (z : RationalPoint2 X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J + M * Real.log |(discr F : ℝ)| ≤
            placeLogSum (fun β => z.val (logJacobianDet X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          HasBoundedRelation e (c * J) fun i => z.val (X.T i)
def FrameRelationFromDerivationModel : Prop := Derivations2.HasDerivationFrameModel → ModelPlaceLogSumRelationBound → FrameLogJacobianRelationBound

def PairLogJacobianHeightBound : Prop := ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.logJacobian2 (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ (G : Finset P.K) (M : ℕ), ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : RationalPoint2 P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        placeLogSum (fun β => z.val (P.logJacobian2 (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + M * Real.log |(discr F : ℝ)| + C
def PairBoundFromFrameRelation : Prop := DualDerivationsExist → JacobianContractionBound → FrameLogJacobianRelationBound → PairLogJacobianHeightBound

def SpecializationBoundFromPairBound : Prop := PairLogJacobianHeightBound → LogFormSpecializationHeightBound2
def WeightedCopyBoundsFromPairBound : Prop := WeightedCopyFamily.frameSelectionHeightBound → PairLogJacobianHeightBound →
  ∃ (e B : ℕ → ℕ) (C : ℕ → ℕ → ℕ), WeightedCopyFamily.weightedMinorHeightBound True Set.univ e (fun n _ => B n) C

end ArithmeticCore.GridBoundary
