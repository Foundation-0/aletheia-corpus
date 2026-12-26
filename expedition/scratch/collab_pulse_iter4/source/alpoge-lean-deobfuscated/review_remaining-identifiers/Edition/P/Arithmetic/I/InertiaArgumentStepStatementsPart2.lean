/- Reading edition
States as propositions the main steps of the reduction, including a spanning principle for
Witt coordinate polynomials, approximation and degree-balance conditions, stage-data
existence, inertia finiteness and their final assembly.
-/

import P.Arithmetic.S.StagedRuleSystemConstructionPart2
import P.Arithmetic.C.ConicVertexCoordinatesAndCongruencesPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)
open ArithmeticCore.E ArithmeticCore.E.PositivelyHomogeneous

variable [Size2]

def hTwoLeC : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], Size2.exists_bounded_coeffs_det_ne_zero d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : CoordPolynomial K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ weightAtMost p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ Size2.exists_bounded_coeffs_det_ne_zero d n M) →
        Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval ω (Ξ l)) (indicatorWeight2 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval z (Ξ l)) (indicatorWeight2 T) θ'

def RelationMonomialMembership : Prop := TranslatedWeightCongruenceMonotonicity → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    IsNearInteger p n y' (vertexInput (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : WittMultiIndex (fun _ : κ => n)) (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) (radius15 : ℝ),
      3 * errorThreshold2 k s * N < indexWeight p 1 B → A ∈ weightAtMost p _ _ 1 radius15 → k * indexWeight p 1 B + radius15 < N →
      supportBelow p N y' (stageGridConstraintJoin κ n i ⊓ baseConstraint κ n) (copyIndex (κ := κ) (φ := φ) (s := s) p n
        (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (fun c => aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c))
          (monomial B 1)) * A)

def FrobeniusPowerMembership : Prop := TranslatedWeightCongruenceMonotonicity → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    IsNearInteger p n y' (vertexInput (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) (radius15 : ℝ),
      0 ≤ gg → (gg + 3 * errorThreshold2 k s) * N < E → A ∈ weightAtMost p _ _ 1 radius15 → k * (E : ℝ) + radius15 < N →
      supportBelow p N y' (stageGridConstraintJoin κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + errorThreshold2 k s)))
        (copyIndex (κ := κ) (φ := φ) (s := s) p n (wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def WittExpansionRemainderMembership : Prop := TranslatedWeightCongruenceMonotonicity → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ),
    IsNearInteger p n y' (vertexInput (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)) (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) (scale23 radius15 : ℝ),
      0 < (i : ℕ) → C ∈ weightAtMost p _ _ 1 scale23 → A ∈ weightAtMost p _ _ 1 radius15 → scale23 + radius15 < N →
      ∃ S : Finset (WittMultiIndex (fun _ : ι => n)), (∀ J ∈ S, indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N ∧
          copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (coordDifferenceWitt (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈ weightAtMost p _ _ 1 scale23 ∧
          ∀ i' : Fin s, i' < i → copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (coordDifferenceWitt (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈
              weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i')) (2 * errorThreshold2 k s * N)) ∧
        supportBelow p N y' (stageGridConstraintJoin κ n i) (copyIndex (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (coordDifferenceWitt (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) * A)


section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def ApproximatesRuleData (x : RuleParameters ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + hEvalAux7 k / k ≤ roundedWeight x l ∧ (roundedWeight x l : ℝ) ≤ τ l + hEvalAux7 k / k + 3 / Size2.sz k) ∧
  (∀ i : Fin s, γ i + 2 * hEvalAux7 k ≤ roundedThreshold x i)

open Classical in
def DegreeBalance (x : RuleParameters ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, adjustedWeightThreshold k s (i + 1) (roundedThreshold x i) + growthScale k s (i + 1) * hEvalAux7 k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f) ≤ growthScale k s (i + 1) * (k : ℝ) ^ 2 / 3)
end

def SizeAndRuleSystemWellFormed : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → ScaleBounds3 ι κ φ n s k →
  k < Size2.sz k ∧ ∀ x : RuleParameters ι φ s k, (ruleSystem ι κ φ n s k x).WellFormed

def ExistsAdmissibleRuleParameters : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (weight4 : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ weight4 j f ∧ weight4 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * weight4 j f) →
    ∃ x : RuleParameters ι φ s k, ApproximatesRuleData x g τ γ ∧ DegreeBalance x (fun i f => weight4 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (Size2.sz k : ℝ) ≤ weight4 i f)

def InertiaFiniteness : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → ScaleBounds3 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : RuleParameters ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ),
    ApproximatesRuleData x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    Size2.sz k < p → (Size2.sz k : ℝ) ≤ N → N ^ 3 ≤ p → IsNearInteger p n y' (vertexInput (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (hInCone k s (i + 1) N) → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)),
      (∀ a, P a ∈ stageSubmodule p n k (fun c => aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c)) τ γ
          (fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s), R ∈ weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i)) (stageError k s (i + 1) * N) →
        R ∈ weightAtMost p _ _ 1 (tailOffsetBound k s (i + 1) * N) →
        ∃ h : (∏ a, copyIndex (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ truncatedSpace p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) N,
          (⟨_, h⟩ : truncatedSpace p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) N) ∈ expressionSubmodule p (coordinateDepth ι κ φ n s) N y' (leftConstraintExpr κ n x i)

def StageRelativeDimensionGainBound : Prop := PointMorphisms → TranslatedWeightCongruenceMonotonicity → hTwoLeC → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → ScaleBounds3 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : RuleParameters ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ) (dp : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    Size2.sz k < p → (Size2.sz k : ℝ) ≤ N → N ^ 3 ≤ p → IsNearInteger p n y' (vertexInput (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → DegreeBalance x dq →
    (ruleSystem ι κ φ n s k x).rulesInequality p N y' dp →
    ∀ i : Fin s, relativeDimensionGain p (coordinateDepth ι κ φ n s) N y' (stageConstraint κ n i) (leftConstraintExpr κ n x i) ≤ baseSet2 k s i / Size2.sz k

def WittVanishingFromStageBounds : Prop := PointMorphisms → DimensionGainOfNonzeroEvaluation → TranslatedWeightCongruenceMonotonicity → hTwoLeC → InertiaFiniteness → StageRelativeDimensionGainBound → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → ScaleBounds3 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : RuleParameters ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ) (dp : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    Size2.sz k < p → (Size2.sz k : ℝ) ≤ N → N ^ 3 ≤ p → IsNearInteger p n y' (vertexInput (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → DegreeBalance x dq →
    (ruleSystem ι κ φ n s k x).rulesInequality p N y' dp →
    ApproximatesRuleData x g τ γ → wittVanishingCondition n s k p z ρ u g τ γ

def CopiedProductWeightBound : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : RuleParameters ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    ApproximatesRuleData x g τ γ → (Size2.sz k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)),
    (m : ℝ) ≤ growthScale k s (i + 1) * N → (∀ a, P a ∈ weightAtMost p _ _ 1 k ⊓ weightAtMost p _ _ τ (γ i)) →
    ∀ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s), R ∈ weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i)) (stageError k s (i + 1) * N) →
      (∏ a, copyIndex (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        weightBelow p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (fun l => (stageWeight3 κ x i l : ℝ)) (adjustedWeightThreshold k s (i + 1) (roundedThreshold x i) * N)

def StageMembershipFromComponentBounds : Prop := TranslatedWeightCongruenceMonotonicity → CopiedProductWeightBound → RenamedWittWeightBounds → RelationMonomialMembership → FrobeniusPowerMembership → WittExpansionRemainderMembership → InertiaFiniteness

def RuleSystemBaseWeightBound : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : RuleParameters ι φ s k), 1 ≤ k →
  ∀ l, (ruleSystem ι κ φ n s k x).τ l ≤ 1

def conicApproxCertificate : Prop := GridEvaluationLogHeightBound → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → ScaleBounds3 ι κ φ n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : RuleParameters ι φ s k),
    (((Q + 1) * Size2.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ integerLogHeight (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * Size2.sz k : ℕ) : ℝ) * (integerLogHeight (y l) - e l * Real.log q) ≤ J) →
    (∀ i, SmallHeight k ((Q + 1) * Size2.sz k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) → ApproximatesRuleData x g τ γ →
    AdmissibleCoordinates (ruleSystem ι κ φ n s k x) Q J q (vertexCoordValue (s := s) (k := k) n y w ρ pl) (vertexCoordExponent (s := s) (k := k) n e pl)

end ArithmeticCore.ConstantTuple2.CoordinateVanishing
