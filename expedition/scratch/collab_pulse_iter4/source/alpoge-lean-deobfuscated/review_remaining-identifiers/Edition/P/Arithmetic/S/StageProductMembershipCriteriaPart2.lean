/- Reading edition
Defines copied Witt coordinates and states how weight estimates, relation substitutions,
Frobenius powers, and expansion remainders yield membership in stage expression
submodules.
-/

import P.Arithmetic.C.ConstantTupleReductionStatementsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime] (N : ℝ)

def supportBelow (y : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ) (w : LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k))))
    (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ truncatedSpace p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) N, (⟨Q, h⟩ : truncatedSpace p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) N) ∈ expressionSubmodule p _ N y w

variable (n) in
def copyCoordIndex (i : Fin s) (v : CoordIndex (fun _ : ι => n)) : CoordIndex (coordinateDepth ι κ φ n s) := ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
def copyRename (i : Fin s) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) →ₐ[PrimeCoordinates.PrimeFieldClosure p] CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s) :=
  rename (copyCoordIndex (κ := κ) (φ := φ) n i)
def extendedWittVariables : CoordinateFamily p (AuxiliaryBounds ι κ φ s) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) := wittVariables p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p)
def coordDifferenceWitt (i : Fin s) : CoordinateFamily p ι (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) :=
  fun l => extendedWittVariables (κ := κ) (φ := φ) (n := n) p (.inl l) - extendedWittVariables (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))
end

def CopiedProductWeightBound : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : RuleParameters ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    ApproximatesRuleData x g τ γ → (importedConstantSizeC k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)),
    (m : ℝ) ≤ growthScale k s (i + 1) * N → (∀ a, P a ∈ weightAtMost p _ _ 1 k ⊓ weightAtMost p _ _ τ (γ i)) →
    ∀ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s), R ∈ weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i)) (stageError k s (i + 1) * N) →
      (∏ a, copyIndex (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        weightBelow p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (fun l => (stageWeight3 κ x i l : ℝ)) (adjustedWeightThreshold k s (i + 1) (roundedThreshold x i) * N)

def RelationMonomialMembership : Prop := TranslatedWeightCongruenceMonotonicity → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    importedConstantSizeC k < p → (importedConstantSizeC k : ℝ) ≤ N → IsNearInteger p n y' (vertexInput (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : WittMultiIndex (fun _ : κ => n)) (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) (radius15 : ℝ),
      3 * errorThreshold2 k s * N < indexWeight p 1 B → A ∈ weightAtMost p _ _ 1 radius15 → k * indexWeight p 1 B + radius15 < N →
      supportBelow p N y' (stageTupleConstraintJoin κ n i ⊓ baseConstraint κ n) (copyIndex (κ := κ) (φ := φ) (s := s) p n
        (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (fun c => aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c))
          (monomial B 1)) * A)

def FrobeniusPowerMembership : Prop := TranslatedWeightCongruenceMonotonicity → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    importedConstantSizeC k < p → (importedConstantSizeC k : ℝ) ≤ N → IsNearInteger p n y' (vertexInput (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) (radius15 : ℝ),
      0 ≤ gg → (gg + 3 * errorThreshold2 k s) * N < E → A ∈ weightAtMost p _ _ 1 radius15 → k * (E : ℝ) + radius15 < N →
      supportBelow p N y' (stageTupleConstraintJoin κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + errorThreshold2 k s)))
        (copyIndex (κ := κ) (φ := φ) (s := s) p n (wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def WittExpansionRemainderMembership : Prop := TranslatedWeightCongruenceMonotonicity → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ),
    importedConstantSizeC k < p → (importedConstantSizeC k : ℝ) ≤ N → IsNearInteger p n y' (vertexInput (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)) (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) (scale23 radius15 : ℝ),
      0 < (i : ℕ) → C ∈ weightAtMost p _ _ 1 scale23 → A ∈ weightAtMost p _ _ 1 radius15 → scale23 + radius15 < N →
      ∃ S : Finset (WittMultiIndex (fun _ : ι => n)), (∀ J ∈ S, indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N ∧
          copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (coordDifferenceWitt (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈ weightAtMost p _ _ 1 scale23 ∧
          ∀ i' : Fin s, i' < i → copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (coordDifferenceWitt (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈
              weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i')) (2 * errorThreshold2 k s * N)) ∧
        supportBelow p N y' (stageTupleConstraintJoin κ n i) (copyIndex (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (coordDifferenceWitt (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) * A)

def RenamedWittWeightBounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, copyIndex (κ := κ) (φ := φ) (s := s) p n (wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      weightAtMost p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) 1 k) ∧
  ∀ B : WittMultiIndex (fun _ : κ => n), copyIndex (κ := κ) (φ := φ) (s := s) p n
      (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (fun c => aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c)) (monomial B 1)) ∈
    weightAtMost p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) 1 (k * indexWeight p 1 B)

def StageMembershipFromComponentBounds : Prop := TranslatedWeightCongruenceMonotonicity → ConstantTupleScaleBounds → CopiedProductWeightBound → RenamedWittWeightBounds → RelationMonomialMembership → FrobeniusPowerMembership → WittExpansionRemainderMembership → InertiaFiniteness

end ArithmeticCore.ConstantTuple2
