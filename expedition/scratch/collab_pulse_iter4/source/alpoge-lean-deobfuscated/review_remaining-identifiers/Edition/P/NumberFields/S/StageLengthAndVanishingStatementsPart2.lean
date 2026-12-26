/- Reading edition
States stagewise bounds on normalized dimension gain and formulates how these bounds
combine with null membership and auxiliary estimates to imply vanishing.
-/

import P.NumberFields.N.NullMembershipReductionStatementsPart2
import P.NumberFields.W.WittPolynomialGridEvaluationPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

def StageNormalizedDimensionGainBound : Prop := NormalizedGainProperties → TranslatedAboveMono → FiltrationTransfer →
    ConstantTupleScaleBounds → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι)
    (x : RuleParameters ι Unit s k) (N : ℝ) (dp : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ Unit s →
        ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    importedConstantSizeC k < p → (importedConstantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → DegreeBalance x dq →
    E.approximateRuleInequalities (ruleSystem ι κ Unit n s k x) (normalizedDimensionGain p
        (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl)) dp (1 /
        (importedConstantSizeC k : ℝ)) →
    ∀ i : Fin s, normalizedDimensionGain p (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k :=
        k) n z ρ pl) (stageConstraint κ n i) (leftConstraintExpr κ n x i) ≤ baseSet2 k s i / importedConstantSizeC k

def WittNullSpaceVanishingFromStageBounds : Prop := NormalizedGainProperties → GainLowerBoundFromMultiplier →
    TranslatedAboveMono → FiltrationTransfer → nullMembershipStatement → StageNormalizedDimensionGainBound →
    ConstantTupleScaleBounds → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : RuleParameters ι Unit s k) (N : ℝ)
    (dp : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    importedConstantSizeC k < p → (importedConstantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → DegreeBalance x dq →
    E.approximateRuleInequalities (ruleSystem ι κ Unit n s k x) (normalizedDimensionGain p
        (coordinateDepth ι κ Unit n s) N (vertexWittFamily (s := s) (k := k) n z ρ pl)) dp (1 /
        (importedConstantSizeC k : ℝ)) →
    ApproximatesRuleData x (fun j _ => g j) τ γ → vanishesOnWittNullSpace p n s k z ρ pl g τ γ

end ArithmeticCore.NumberFields.PrimeSelectionBound
