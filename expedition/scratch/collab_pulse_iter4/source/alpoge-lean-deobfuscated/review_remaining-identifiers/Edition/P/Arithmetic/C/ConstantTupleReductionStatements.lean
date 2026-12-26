/- Reading edition
Defines rounding and degree balance conditions and states the estimates connecting tuple
selection, rule system validity, relative dimension gains, and Witt polynomial vanishing.
-/

import P.Arithmetic.C.ConstantTupleRuleSystemConstruction
import P.Arithmetic.R.RelativeDimensionGainAndNonvanishing
import P.Arithmetic.W.WittGridExtensionAndRecursiveBounds
import P.Arithmetic.T.TranslatedWeightCongruenceInclusion

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def ApproximatesRuleData (x : RuleParameters ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + hEvalAux7 k / k ≤ roundedWeight x l ∧ (roundedWeight x l : ℝ) ≤ τ l + hEvalAux7 k / k + 3 / importedConstantSizeC k) ∧
  (∀ i : Fin s, γ i + 2 * hEvalAux7 k ≤ roundedThreshold x i)

open Classical in
def DegreeBalance (x : RuleParameters ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, adjustedWeightThreshold k s (i + 1) (roundedThreshold x i) + growthScale k s (i + 1) * hEvalAux7 k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f) ≤ growthScale k s (i + 1) * (k : ℝ) ^ 2 / 3)

def SizeParams (x : RuleParameters ι φ s k) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) : Prop :=
  ApproximatesRuleData x g τ γ ∧ DegreeBalance x (fun i f => integerLogHeight (eval z (u i f)) / J)

def IsNearInteger (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop := ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]

def stageSubmodule (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : CoordinateFamily p κ (CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι =>
        n) (j : ℕ) : Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) :=
  weightAtMost p _ _ 1 k ⊓ weightAtMost p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ relationSpace p _ n k r ⊔ null p _ n k r τ γ U j) * weightAtMost p _ _ 1 k
end

def ConstantTupleScaleBounds : Prop := ∀ k s : ℕ, 1 ≤ k → s ≤ k →
  baseSet2 k s s / importedConstantSizeC k < (errorThreshold2 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) ∧
      0 < errorThreshold2 k s ∧ 2 ≤ errorThreshold2 k s * importedConstantSizeC k ∧
  tailOffsetBound k s 0 < 1 ∧ (∀ d n : ℕ, d ≤ k → n ≤ k → hRename2 d n k s < importedConstantSizeC k ∧
    (k + 1 : ℝ) * Real.log ((hRename2 d n k s + 2) * (k + 1)) + 2 ≤ hEvalAux7 k / k * importedConstantSizeC k ∧
    (k + 2) ^ (2 * k + 2) * ((hRename2 d n k s + 2) ^ k + 8) ≤ importedConstantSizeC k) ∧
  (4 * k ^ 2 + 2 * k + 1) * k ≤ importedConstantSizeC k ∧
  (k : ℝ) * Real.log (importedConstantSizeC k) + k * Real.log (k + 1) + 2 ≤ importedConstantSizeC k / (12 * (k : ℝ) ^ 3)

def SizeAndRuleSystemWellFormed : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  k < importedConstantSizeC k ∧ ∀ x : RuleParameters ι φ s k, (ruleSystem ι κ φ n s k x).WellFormed

def ExistsAdmissibleRuleParameters : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k →
    Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (weight4 : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ weight4 j f ∧ weight4 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * weight4 j f) →
    ∃ x : RuleParameters ι φ s k, ApproximatesRuleData x g τ γ ∧ DegreeBalance x (fun i f => weight4 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (importedConstantSizeC k : ℝ) ≤ weight4 i f)

def GridEvaluationLogHeightBound : Prop := ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → SmallHeight k Q J F →
  integerLogHeight (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def RoundedTupleValidity : Prop := GridEvaluationLogHeightBound → ConstantTupleScaleBounds →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : RuleParameters ι φ s k), (((Q + 1) * importedConstantSizeC k : ℕ) : ℝ) ≤ J →
    arithmeticHypotheses s k ((Q + 1) * importedConstantSizeC k) J z ρ u g τ γ → ApproximatesRuleData x g τ γ →
    (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 1 / (importedConstantSizeC k : ℝ) ≤ integerLogHeight (eval z (u i f)) / J) →
    (ruleSystem ι κ φ n s k x).Val Q J (vertexInput (s := s) (k := k) n z ρ u)

def ValidBalancedTupleExistence : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * importedConstantSizeC k : ℕ) : ℝ) ≤ J → arithmeticHypotheses s k ((Q +
        1) * importedConstantSizeC k) J z ρ u g τ γ →
    ∃ x : RuleParameters ι φ s k, (ruleSystem ι κ φ n s k x).Val Q J (vertexInput (s := s) (k := k) n z ρ u) ∧ SizeParams x J z u g τ γ

def InertiaFiniteness : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : RuleParameters ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ),
    ApproximatesRuleData x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    importedConstantSizeC k < p → (importedConstantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p → IsNearInteger p n y' (vertexInput (s :=
        s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (hInCone k s (i + 1) N) → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)),
      (∀ a, P a ∈ stageSubmodule p n k (fun c => aeval (wittVariables p (fun _ : ι =>
          n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c)) τ γ
          (fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s),
          R ∈ weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i)) (stageError k s (i + 1) * N) →
        R ∈ weightAtMost p _ _ 1 (tailOffsetBound k s (i + 1) * N) →
        ∃ h : (∏ a, copyIndex (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ truncatedSpace p (coordinateDepth ι κ φ n s)
            (PrimeCoordinates.PrimeFieldClosure p) N,
          (⟨_, h⟩ : truncatedSpace p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) N) ∈
              expressionSubmodule p (coordinateDepth ι κ φ n s) N y' (leftConstraintExpr κ n x i)

def StageRelativeDimensionGainBound : Prop := PointMorphisms → TranslatedWeightCongruenceMonotonicity → hTwoLeC →
    ConstantTupleScaleBounds → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : RuleParameters ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ) (dp : VertexInputIndex ι s
        (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    importedConstantSizeC k < p → (importedConstantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p → IsNearInteger p n y' (vertexInput (s :=
        s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → DegreeBalance x dq →
    (ruleSystem ι κ φ n s k x).rulesInequality p N y' dp →
    ∀ i : Fin s, relativeDimensionGain p (coordinateDepth ι κ φ n s) N y' (stageConstraint κ n i)
        (leftConstraintExpr κ n x i) ≤ baseSet2 k s i / importedConstantSizeC k

def WittVanishingFromStageBounds : Prop := PointMorphisms → DimensionGainOfNonzeroEvaluation →
    TranslatedWeightCongruenceMonotonicity → hTwoLeC → InertiaFiniteness → StageRelativeDimensionGainBound →
    ConstantTupleScaleBounds → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : RuleParameters ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ) (dp : VertexInputIndex ι s
        (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    importedConstantSizeC k < p → (importedConstantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p → IsNearInteger p n y' (vertexInput (s :=
        s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → DegreeBalance x dq →
    (ruleSystem ι κ φ n s k x).rulesInequality p N y' dp →
    ApproximatesRuleData x g τ γ → wittVanishingCondition n s k p z ρ u g τ γ

end ArithmeticCore.ConstantTuple2
