/- Reading edition
Defines uniform Witt polynomial and bounded relation conditions, then combines their
reductions with arithmetic place estimates to obtain the frame height criterion.
-/

module
public import P.Vojta.M.ModelEliminationStatementChain

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AuxiliaryTower
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials NumberField Module StatementData
open ArithmeticCore.UniformSelection.Core (ImportedModel)

def StageSizeCondition {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (𝒞 : Set (FrameExponentData Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p), VanishesOnIdeal I c →
    ∃ Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ weightAtMost p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ weightAtMost p _ _ 1 k ∧ κ.CoordDual 𝓜 l D p n c Q R

def uniformTowerWittPolynomialStatement : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s :
    ℕ) (𝓜 : ImportedModel γ s Φ B), 0 < s →
  ∃ D c : ℕ, ∀ l : ℕ, ∃ n W k : ℕ, 0 < n ∧ ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), ModelRelationsHold 𝓜 I →
    StageSizeCondition 𝓜 I {κ | κ.Admissible3 l c W A} l D n k (max k A)

def towerBoundedRelationCriterion : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    ModelRelationsHold 𝓜 I → HasCoordinateWitnesses 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e : ℕ,
    ∀ (𝒞 : Set (FrameExponentData Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite → StageSizeCondition 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → FrameExponentData Φ B s) (b : FinitePlace F → FrameExponentData Φ B s),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → VanishesOnIdeal I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → evaluationHom2 c t 𝓜.dl ≠ 0 → evalCoeffPoly c t ϑ 𝓜.W = 0 →
          (∀ f, evaluationHom2 c t 𝓜.dl * v f = evalCoeffPoly c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).expTower 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).expTower 𝓜 v u i) ≤ 1) →
          d * J ≤ negativeLocalLogSum (fun κ : FrameExponentData Φ B s =>
              κ.evalFrameMonomial 𝓜 l D v u) a b → HasBoundedRelation e (r * J) t

def towerWittPolynomialReduction : Prop := modelRealizationStatement → frameConstructionStatement →
  (∀ (p : ℕ) [Fact p.Prime], ArithmeticCore.UniformSelection.Approximation3.ChartTreeReductionBound p
      (PrimeCoordinates.PrimeFieldClosure p)) → uniformTowerWittPolynomialStatement

def towerBoundedRelationReduction : Prop :=
  WittConstruction.FamilyEliminationBounds → Auxiliary11 → selectedPlaceHeightBound →
      (RepresentationRelationsHold fun _ => True) → towerBoundedRelationCriterion

def frameHeightCriterionReduction : Prop := uniformTowerWittPolynomialStatement → towerBoundedRelationCriterion →
    boundedTowerDataFiniteStatement → AuxiliaryTowerChoice → SmallAuxPolynomialOfPlaceLogJacobianSum Set.univ

theorem frame_height_of_auxiliary_inputs (witt_auxiliary_poly_exists_of_prime : ∀ (p : ℕ) [Fact p.Prime],
    ArithmeticCore.UniformSelection.Approximation3.ChartTreeReductionBound p (PrimeCoordinates.PrimeFieldClosure p))
    (family : WittConstruction.FamilyEliminationBounds) (Lemmas2 : modelRealizationStatement) (homogenizeOn :
        frameConstructionStatement) (cover : Auxiliary11)
    (finite : boundedTowerDataFiniteStatement) (sizes : selectedPlaceHeightBound) (values :
        finitePlaceNormPowerStatement) (below : finitePlacePrimeAndLogBound) (loc : localTowerNormalizationStatement)
    (height : natCastAndInverseHeightBound) (exists_uniform_multiplier_of_lifts : ramifiedUniformizerReduction)
        (choice : auxiliaryPlaceSumReduction) (forms2 : towerWittPolynomialReduction)
    (formula : towerBoundedRelationReduction) (gate : frameHeightCriterionReduction) : ModelReductionStep := fun product =>
  gate (forms2 Lemmas2 homogenizeOn witt_auxiliary_poly_exists_of_prime) (formula family cover sizes product) finite
    (choice sizes values (exists_uniform_multiplier_of_lifts below) loc height)

end ArithmeticCore.V.AuxiliaryTower
