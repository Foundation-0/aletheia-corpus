/- Reading edition
Defines propositions about memberships of substituted monomials, Frobenius powers and copy
expansions in lattice-expression subspaces, and assembles them into statements bounding
stage lengths and deriving vanishing from approximate rule inequalities.
-/

import P.NumberFields.S.StageLengthAndVanishingStatementsPart3
import P.NumberFields.A.ArithmeticTupleCompatibilityStatementsPart3
import P.Arithmetic.I.InertiaArgumentStepStatementsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.PrimeSelectionBound HeightElimination
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

variable [Size2]

def CopiedRelationMonomialEstimate : Prop := TranslatedAboveMono → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) →
    ∀ (i : Fin s) (B : WittMultiIndex (fun _ : κ => n)) (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) (radius15 : ℝ),
      3 * errorThreshold2 k s * N < indexWeight p 1 B → A ∈ weightAtMost p _ _ 1 radius15 → k * indexWeight p 1 B + radius15 < N →
      satisfiesExpression p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl) (stageGridConstraintJoin κ n i ⊓ baseConstraint κ n)
        (copyIndex (κ := κ) (φ := Unit) (s := s) p n
          (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (substitutedWittFamily p n ρ) (monomial B 1)) * A)

def CopiedFrobeniusPowerEstimate : Prop := TranslatedAboveMono → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) (radius15 : ℝ),
      0 ≤ gg → (gg + 3 * errorThreshold2 k s) * N < E → A ∈ weightAtMost p _ _ 1 radius15 → k * (E : ℝ) + radius15 < N →
      satisfiesExpression p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl)
        (stageGridConstraintJoin κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + errorThreshold2 k s)))
        (copyIndex (κ := κ) (φ := Unit) (s := s) p n (wittFrobeniusSubstitution p _ _ (X (pl i))) ^ E * A)

def WittDifferenceMonomialEstimate : Prop := TranslatedAboveMono → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)) (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) (scale23 radius15 : ℝ),
      0 < (i : ℕ) → C ∈ weightAtMost p _ _ 1 scale23 → A ∈ weightAtMost p _ _ 1 radius15 → scale23 + radius15 < N →
      ∃ S : Finset (WittMultiIndex (fun _ : ι => n)), (∀ J ∈ S, indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N ∧
          copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              weightAtMost p _ _ 1 scale23 ∧
          ∀ i' : Fin s, i' < i → copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i')) (2 * errorThreshold2 k s * N)) ∧
        satisfiesExpression p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl) (stageGridConstraintJoin κ n i) (copyIndex (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) * A)


def nullMembershipStatement : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → ScaleBounds3 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : RuleParameters ι Unit s k) (N : ℝ),
    ApproximatesRuleData x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    Size2.sz k < p → (Size2.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (hInCone k s (i + 1) N) → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)),
      (∀ a, P a ∈ stageSubmodule p n k (substitutedWittFamily p n ρ) τ γ (fun j (_ : Unit) => wittFrobeniusSubstitution p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s), R ∈ weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i)) (stageError k s (i + 1) * N) →
        R ∈ weightAtMost p _ _ 1 (tailOffsetBound k s (i + 1) * N) →
        satisfiesExpression p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl) (leftConstraintExpr κ n x i)
          ((∏ a, copyIndex (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def StageEstimateFromAuxiliaryEstimates : Prop := TranslatedAboveMono → CopiedProductWeightBound → CopyIndexWeightBounds → CopiedRelationMonomialEstimate → CopiedFrobeniusPowerEstimate → WittDifferenceMonomialEstimate → nullMembershipStatement

def StageNormalizedDimensionGainBound : Prop := NormalizedGainProperties → TranslatedAboveMono → GridInterpolationBound Size2.exists_bounded_coeffs_det_ne_zero → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → ScaleBounds3 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι)
    (x : RuleParameters ι Unit s k) (N : ℝ) (dp : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    Size2.sz k < p → (Size2.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → DegreeBalance x dq →
    E.approximateRuleInequalities (ruleSystem ι κ Unit n s k x) (normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl)) dp (1 / (Size2.sz k : ℝ)) →
    ∀ i : Fin s, normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl) (stageConstraint κ n i) (leftConstraintExpr κ n x i) ≤ baseSet2 k s i / Size2.sz k

def WittNullSpaceVanishingFromStageBounds : Prop := NormalizedGainProperties → GainLowerBoundFromMultiplier → TranslatedAboveMono → GridInterpolationBound Size2.exists_bounded_coeffs_det_ne_zero → nullMembershipStatement → StageNormalizedDimensionGainBound → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → ScaleBounds3 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : RuleParameters ι Unit s k) (N : ℝ)
    (dp : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    Size2.sz k < p → (Size2.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → DegreeBalance x dq →
    E.approximateRuleInequalities (ruleSystem ι κ Unit n s k x) (normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl)) dp (1 / (Size2.sz k : ℝ)) →
    ApproximatesRuleData x (fun j _ => g j) τ γ → vanishesOnWittNullSpace p n s k z ρ pl g τ γ

def UnitRulesHaveAtMostOnePlacement : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : RuleParameters ι Unit s k),
  hasAtMostOnePlacement (ruleSystem ι κ Unit n s k x)

def RuleCoordinateAdmissibility : Prop := LogHouseEvalBound → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → ScaleBounds3 ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : RuleParameters ι Unit s k),
    (((Q + 1) * Size2.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm2 (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * Size2.sz k : ℕ) : ℝ) * (logHouse (y l) - e l * Real.log q) ≤ J) →
    (∀ i, hasDegreeAndHeightBound k ((Q + 1) * Size2.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → ApproximatesRuleData x (fun j _ => g j) τ γ →
    AdmissibleRuleCoordinates (ruleSystem ι κ Unit n s k x) Q J q M (integralInputTuple (s := s) (k := k) n y ρ pl)
      (inputDenominatorExp (s := s) (k := k) n e pl)

end ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
