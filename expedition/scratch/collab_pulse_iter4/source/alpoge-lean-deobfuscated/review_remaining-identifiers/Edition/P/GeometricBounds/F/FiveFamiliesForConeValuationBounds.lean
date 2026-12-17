/- Reading edition
Defines logarithmic weights from five coordinate families and states the analytic and
valuation conditions that connect these families to bounds for cone systems.
-/

import P.GeometricBounds.W.WeightedConeSystems
import P.GeometricBounds.T.TowerWeightEffectivityCriterion
import P.GeometricBounds.A.AlgebraicAtlasAnalyticModels

noncomputable section

open Module ArithmeticCore.V.Vojta

namespace ArithmeticCore.MilnorWood2.Cone
open ArithmeticModel
open Hyperbolic2 (normSq2 Dominates2)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

structure RepresentsUpperLevels (K : Type) where
  len : ℕ
  w : Fin 5 → Fin len → K
  m : ℕ

namespace RepresentsUpperLevels
variable (P : RepresentsUpperLevels K) {R : Subalgebra k K}

def logNormSq (i : Fin 5) (φ : ComplexPoint R) : ℝ := Real.log (normSq2 (φ.evalFamily (P.w i)))
def ψ : ComplexPoint R → ℝ := (P.m : ℝ)⁻¹ • (P.logNormSq 0 - P.logNormSq 1)
def θ : ComplexPoint R → ℝ := P.logNormSq 2 - P.logNormSq 3

variable (k) in
def HasAdmissibleWeights (E : ℕ) : Prop := 0 < P.m ∧ (∀ i, ∃ l, P.w i l ≠ 0) ∧ (∀ l, Dominates2 k (P.w 2) (P.w 3 l)) ∧
  ∀ (n : ℕ) (ξ : Fin n → K), ∃ T : Finset K, ∀ (D : Fin n → Derivation k K K) (R : Subalgebra k K) (U : BranchedDomain (ComplexPoint R) n),
    IsGoodAnalyticModel U ξ D → IsTranscendenceBasis k ξ → (∀ a ∈ T, a ∈ R) → (∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R) →
      (∃ A : TowerConstants2 (ComplexPoint R), A.MonodromyTranslatesByGrowth U P.ψ ∧ A.TrivialMonodromyIffZeroSlope U P.θ) ∧ U.DirectionalRigidity P.θ ∧
        ∀ ε > (0 : ℝ), U.Vojta ((E : ℝ) • P.ψ - P.logNormSq 4 + ε • U.α)

end RepresentsUpperLevels

def WeightedFormValuationBound : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n E j e : ℕ) (P : RepresentsUpperLevels K)
  (D : Basis (Fin n) K (Derivation k K K)), 0 < n → FiniteDimensional (IntermediateField.adjoin k (Set.range (P.w 4))) K →
  P.HasAdmissibleWeights k E → ∃ f ≠ (0 : K), ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∃ u : Fin n → K,
    ((∃ l', ∀ l, O.valuation (P.w 2 l) ≤ O.valuation (P.w 3 l')) → ∀ i, O.valuation (u i) = 1) ∧
      ∀ B, 1 ≤ B → (∀ p, O.valuation (P.w 4 p) ≤ B) → ∀ l p, ∃ l', O.valuation (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤
        O.valuation (P.w 1 l') ^ j * B ^ (n + 2) * O.valuation (placeVolumeSum D u) ^ (j * P.m + e * E + 1)

def System.HasWeightedFormRepresentation (Q : System) : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (c : ℕ)
  (x : Fin Q.N → K), Q.IsPoint2 x → gen x = ⊤ → Q.IsSplitAlong (algebraMap K L ∘ x) →
  (Q.forms2 (algebraMap K L ∘ x)).encard ≤ c → ∃ P : RepresentsUpperLevels K, P.m ∣ Q.valuationExponent c ∧ P.HasAdmissibleWeights ℚ Q.E ∧
    insert 0 (Set.range (P.w 4)) = insert 0 (Set.range (Q.pow x)) ∧ ∀ O : ValuationSubring L, (∀ a : ℚ, (a : L) ∈ O) →
      (∀ a, Q.ImportedBelow (algebraMap K L ∘ x) O a → ∀ l', ∃ l,
        O.valuation (a ^ P.m * algebraMap K L (P.w 1 l')) ≤ O.valuation (algebraMap K L (P.w 0 l))) ∧
      (Q.Good (algebraMap K L ∘ x) O → ∃ l', ∀ l,
        O.valuation (algebraMap K L (P.w 2 l)) ≤ O.valuation (algebraMap K L (P.w 3 l')))

def SystemBoundFromWeightedForms : Prop := ∀ Q : System, Q.BoxEstimates → Q.HasWeightedFormRepresentation → Q.Approximation3

end ArithmeticCore.MilnorWood2.Cone
