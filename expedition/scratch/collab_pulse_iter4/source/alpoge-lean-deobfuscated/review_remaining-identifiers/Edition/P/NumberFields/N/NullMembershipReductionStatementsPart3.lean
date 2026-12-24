/- Reading edition
Defines null membership and its reduction to substitution weight bounds and membership
statements for substituted monomials, Frobenius powers and expansion remainders.
-/

import P.NumberFields.N.NormalizedDimensionAndLocalityAxiomsPart3
import P.Arithmetic.S.StageProductMembershipCriteriaPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

def nullMembershipStatement : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : RuleParameters ι Unit s k) (N : ℝ),
    ApproximatesRuleData x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    importedConstantSizeC k < p → (importedConstantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (hInCone k s (i + 1) N) → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)),
      (∀ a, P a ∈ stageSubmodule p n k (substitutedWittFamily p n ρ) τ γ (fun j (_ : Unit) => wittFrobeniusSubstitution p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s), R ∈ weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i)) (stageError k s (i + 1) * N) →
        R ∈ weightAtMost p _ _ 1 (tailOffsetBound k s (i + 1) * N) →
        satisfiesExpression p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl) (leftConstraintExpr κ n x i)
          ((∏ a, copyIndex (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def CopiedRelationMonomialEstimate : Prop := TranslatedAboveMono → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) → importedConstantSizeC k < p → (importedConstantSizeC k : ℝ) ≤ N →
    ∀ (i : Fin s) (B : WittMultiIndex (fun _ : κ => n)) (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) (radius15 : ℝ),
      3 * errorThreshold2 k s * N < indexWeight p 1 B → A ∈ weightAtMost p _ _ 1 radius15 → k * indexWeight p 1 B + radius15 < N →
      satisfiesExpression p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl) (stageTupleConstraintJoin κ n i ⊓ baseConstraint κ n)
        (copyIndex (κ := κ) (φ := Unit) (s := s) p n
          (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (substitutedWittFamily p n ρ) (monomial B 1)) * A)

def CopiedFrobeniusPowerEstimate : Prop := TranslatedAboveMono → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (N : ℝ),
    importedConstantSizeC k < p → (importedConstantSizeC k : ℝ) ≤ N →
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) (radius15 : ℝ),
      0 ≤ gg → (gg + 3 * errorThreshold2 k s) * N < E → A ∈ weightAtMost p _ _ 1 radius15 → k * (E : ℝ) + radius15 < N →
      satisfiesExpression p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl)
        (stageTupleConstraintJoin κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + errorThreshold2 k s)))
        (copyIndex (κ := κ) (φ := Unit) (s := s) p n (wittFrobeniusSubstitution p _ _ (X (pl i))) ^ E * A)

def WittDifferenceMonomialEstimate : Prop := TranslatedAboveMono → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (N : ℝ),
    importedConstantSizeC k < p → (importedConstantSizeC k : ℝ) ≤ N →
    ∀ (i : Fin s) (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)) (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) (scale23 radius15 : ℝ),
      0 < (i : ℕ) → C ∈ weightAtMost p _ _ 1 scale23 → A ∈ weightAtMost p _ _ 1 radius15 → scale23 + radius15 < N →
      ∃ S : Finset (WittMultiIndex (fun _ : ι => n)), (∀ J ∈ S, indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N ∧
          copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              weightAtMost p _ _ 1 scale23 ∧
          ∀ i' : Fin s, i' < i → copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i')) (2 * errorThreshold2 k s * N)) ∧
        satisfiesExpression p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl) (stageTupleConstraintJoin κ n i) (copyIndex (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) * A)

def CopyIndexWeightBounds : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι), 0 < n → 1 ≤ k → (∀ c, (ρ c).totalDegree ≤ k) →
  (∀ j, j < s → copyIndex (κ := κ) (φ := Unit) (s := s) p n (wittFrobeniusSubstitution p _ _ (X (pl j))) ∈
      weightAtMost p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) 1 k) ∧
  ∀ B : WittMultiIndex (fun _ : κ => n), copyIndex (κ := κ) (φ := Unit) (s := s) p n
      (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (substitutedWittFamily p n ρ) (monomial B 1)) ∈
    weightAtMost p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) 1 (k * indexWeight p 1 B)

def StageEstimateFromAuxiliaryEstimates : Prop := TranslatedAboveMono → ConstantTupleScaleBounds → CopiedProductWeightBound → CopyIndexWeightBounds → CopiedRelationMonomialEstimate → CopiedFrobeniusPowerEstimate → WittDifferenceMonomialEstimate → nullMembershipStatement

end ArithmeticCore.NumberFields.PrimeSelectionBound
