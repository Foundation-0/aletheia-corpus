/- Reading edition
Defines Witt evaluations, lifted products and weight budgets, then formulates the
reduction and divisibility statements needed to construct auxiliary polynomials.
-/

import P.ExplicitBounds.A.AuxiliaryRelationsAndNullConditions
import P.ExplicitBounds.W.WittInverseAndMinorReductionDefs
import P.ExplicitBounds.I.IteratedWittNullSpaceClosure
import P.ExplicitBounds.W.WittWeightCountingAndFactorization

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def wittRelationFamily2 (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (m : ℕ) :
    CoordinateFamily p (PresentationEquation N q d × Fin d) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        PresentationVariable N q d × Fin d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => wittVariables p (fun _ : PresentationVariable N q d × Fin d => m) (PrimeCoordinates.PrimeFieldClosure p) (l, x.2))
    (auxiliaryRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x.1)

def wittLinearCombination (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordinateFamily p (Fin N) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ :
      PresentationVariable N q d × Fin d => m)
    (a b) * wittVariables p (fun _ : PresentationVariable N q d × Fin d => m) (PrimeCoordinates.PrimeFieldClosure p)
        (PresentationVariable.y b j, i)

def energyWeightedEvaluation (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N =>
        m) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        PresentationVariable N q d × Fin d => m :=
  wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.energy, i)) ^ initialExponent N q d t *
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => m) (wittLinearCombination p N q d m i a) P

def inverseWittMatrix (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (i : Fin d)
    (f : Fin q) : Matrix (Fin N) (Fin N) (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :=
  ((B f).map (σ i))⁻¹
end

def liftedEnergyGProduct (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1 :=
  wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (∏ i : Fin d, X (PresentationVariable.energy,
      i) ^ initialExponent N q d t * X (PresentationVariable.g, i) ^ stageIncrement N q d t)

def liftedBinaryFormProduct2 (p : ℕ) [Fact p.Prime] (N q d t : ℕ)
    (h : Fin d → MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1 :=
  wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (∏ i : Fin d, aeval ![X (PresentationVariable.a,
      i), X (PresentationVariable.fifthSingleton, i)] (h i))

def localWeightBudget (N q d t : ℕ) : ℕ :=
  (initialExponent N q d t * (weightDenominator N q d t + 1) + baseWeightBound N q d t + scalarExponent N q t + typeCount N q t + 4) ^ 4

def halfWeightBudget (N q d t u : ℕ) : ℕ := complexityBound N q d t u / 2

def WeightedEvaluationReduction2 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], complexityBound N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
      (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => wittOrder N q t + 1)
    (γ : ℝ), P ∈ exactWeight p _ _ 1 γ → γ ≤ baseWeightBound N q d t →
    (∀ f j, ev (PrimeCoordinates.PrimeFieldClosure p) _ (matrixActionFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t) N
        (inverseWittMatrix p N q d σ B i f)) P ∈
      weightAtLeast p _ _ (indicatorWeight2 {j}) (importedKappa9 N q t * initialExponent N q d t)) →
    ∃ R' : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1,
      R' ∈ weightAtMost p _ _ 1 (localWeightBudget N q d t) ∧ R' ∈ weightAtMost p _ _ (fun x => variableWeight N q d t c h' x.1)
          (nullWeightThreshold N q d t u h' 0 / d) ∧
      energyWeightedEvaluation p N q d t (wittOrder N q t + 1) i a P - R' ∈
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1) (complexityBound N q d t u)
          (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1)) *
              weightAtMost p _ _ 1 (localWeightBudget N q d t)

def EvaluationDivisibilityReduction : Prop :=
  WittSubstitutionFactorization → DerivativePreservesLowerWeight → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime],
      complexityBound N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
      (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => wittOrder N q t + 1)
    (γ : ℝ), P ∈ exactWeight p _ _ 1 γ → γ ≤ baseWeightBound N q d t →
    (∀ f j, ev (PrimeCoordinates.PrimeFieldClosure p) _ (matrixActionFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t) N
        (inverseWittMatrix p N q d σ B i f)) P ∈
      weightAtLeast p _ _ (indicatorWeight2 {j}) (importedKappa9 N q t * initialExponent N q d t + 1)) →
    energyWeightedEvaluation p N q d t (wittOrder N q t + 1) i a P ∈
      (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p _
          (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.squareInterp, i)) ^ initialExponent N q d t} ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1) (complexityBound N q d t u)
          (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1))) *
              weightAtMost p _ _ 1 (localWeightBudget N q d t)

def BinaryFormProductReduction : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], complexityBound N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N),
    shiftCoeff2 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ stageIncrement N q d t) ∧
    liftedEnergyGProduct p N q d t * liftedBinaryFormProduct2 p N q d t h ∈
      (auxiliaryNullSpace p N q d σ (wittOrder N q t + 1) (complexityBound N q d t u)
          (auxiliaryRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂)
          (variableWeight N q d t c h') (nullWeightThreshold N q d t u h') (nullExponent N q d t u) 1 ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1) (complexityBound N q d t u)
          (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1))) *
        weightAtMost p _ _ 1 (halfWeightBudget N q d t u)

def LiftedRelationMembership : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
      (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
    (x : PresentationEquation N q d) (i : Fin d), 1 ≤ complexityBound N q d t u →
    wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (map ((iterateFrobenius (PrimeCoordinates.PrimeFieldClosure p) p (wittOrder N q t)).comp
                ((WittVector.constantCoeff).comp (σ i)))
              (rename (fun l => (l, i)) (auxiliaryRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x))) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1) (complexityBound N q d t u)
        (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1))

def BinaryFormReductionAssembly : Prop :=
  ExactWeightPolynomialExistence → WittSubstitutionFactorization → DerivativePreservesLowerWeight →
      SignedMinorReductionStatement → LiftedRelationMembership → WeightedEvaluationReduction2 →
      EvaluationDivisibilityReduction → BinaryFormProductReduction

def HalfWeightBudgetBounds : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (initialExponent N q d t + stageIncrement N q d t) : ℕ) +
        4 * (stageCost2 N q d t u (d + 1) + stageExponent3 N q d t u (d + 1) + stageIncrement N q d t + 2) ≤ halfWeightBudget N q d t u ∧
      2 * halfWeightBudget N q d t u ≤ complexityBound N q d t u

def ProductClosureAssembly : Prop := BinaryFormProductReduction → ProductNullSpaceClosure → HalfWeightBudgetBounds →
    LiftedRelationMembership → AuxiliaryNullMembership

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
