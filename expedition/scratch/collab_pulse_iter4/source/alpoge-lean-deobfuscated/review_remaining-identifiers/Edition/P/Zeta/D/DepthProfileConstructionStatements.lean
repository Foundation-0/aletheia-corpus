/- Reading edition
Defines bounded depth profiles, their averaged mass and bucket weight functions, and
states propositions asserting existence of profile families and prime correlation bounds
needed for the zero-density argument.
-/

module

public import P.Zeta.I.IntegerGridProfiles
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.C.ConjugateBoxSumApproximation
public import P.Zeta.P.PrimeShiftCorrelationEstimates
public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def levelCount2 (β₀ η : ℝ) : ℤ := ⌈β₀ / η⌉

def isAdmissibleProfile (β₀ η : ℝ) (n : ℕ) (f : ℤ → ℕ) : Prop :=
  (∀ k, f k ≤ n) ∧ ∀ k, f k ≠ 0 → 0 ≤ k ∧ (k + 1) * η ≤ β₀

def averageProfileMass {N : ℕ} (β₀ η : ℝ) (f : Fin N → ℤ → ℕ) : ℝ :=
  η * ∑ k ∈ Finset.Ico 0 (levelCount2 β₀ η), (∑ t, (f t k : ℝ)) / N

def profileFamilyStatement : Prop :=
  ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → ∃ c₁ C : ℝ, 0 < c₁ ∧ ∀ ϑ δ : ℝ, 0 < ϑ → 0 < δ → ∀ A : ℝ,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N ∧ 1 ≤ M ∧ ((N * n * M : ℕ) : ℝ) ≤ x ^ a' ∧
      (∀ t, isAdmissibleProfile β₀ η n (f t)) ∧ c₁ * n ≤ averageProfileMass β₀ η f ∧
      ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
      ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h : ℝ), FinitePlace2 c B x sc h →
      ∀ J : ∀ α : Fin N × Fin n × Fin M,
          w.VanishingWeights sc ((fun _ => q) α) (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k => f α.1 k - α.2.1) h η),
        w.CombinedApproxBound J (x ^ a')
          (h * (∑ α : Fin N × Fin n × Fin M,
              WeightSystem.wt (WeightSystem.indicatorBelow fun k => f α.1 k - α.2.1) η n 0 (levelCount2 β₀ η)) * Real.log q +
            (N * n * M : ℕ) * h * n ^ 2 * (C * Real.log n + δ * Real.log x))
          (x ^ (-A))

section Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def combineProfiles {K B : ℕ} (g : Fin K → ℤ → ℕ) (g' : Fin B → Bool → ℤ → ℕ) (τ : L ≃ₐ[ℚ] L) :
    Fin K ⊕ Fin B → (L ≃ₐ[ℚ] L) → ℤ → ℕ
  | .inl t, τ' => if τ' = τ then g t else fun _ => 0
  | .inr t, τ' => g' t (decide (τ' = τ))

def galoisProfileStatement : Prop :=
  ∀ w₀ : ZeroEstimates.Field.Quantitative2.Setup2 L, ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → ∃ c₁ C : ℝ, 0 < c₁ ∧ ∀ ϑ δ : ℝ, 0 < ϑ → 0 < δ → ∀ A : ℝ,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∃ (K auxCount4 : ℕ) (g : Fin K → ℤ → ℕ) (g' : Fin auxCount4 → Bool → ℤ → ℕ), 1 ≤ K ∧ (auxCount4 : ℝ) ≤ C * K ∧
      ((K + auxCount4 : ℕ) : ℝ) ≤ x ^ a' ∧ (∀ t, isAdmissibleProfile β₀ η n (g t)) ∧ (∀ t b, isAdmissibleProfile β₀ η n (g' t b)) ∧
      c₁ * n ≤ averageProfileMass β₀ η g ∧
      ∀ (w : ZeroEstimates.Field.Quantitative2.Setup2 L), w.toLocalExpansionData = w₀.toLocalExpansionData →
      ∀ (sc : InfiniteDepthScaling) (h : ℝ), FieldScaleHypotheses w c B x sc h → ∀ τ : L ≃ₐ[ℚ] L,
      ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
      ∀ J : ∀ ν : Fin K ⊕ Fin auxCount4,
          w.VanishingWeightsFamily sc ((fun _ => q) ν) fun τ' => WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (combineProfiles L g g' τ ν τ')) h η,
        conjugateBoxSumApprox w J (x ^ a')
          (h * (∑ ν : Fin K ⊕ Fin auxCount4, ∑ τ' : L ≃ₐ[ℚ] L,
              WeightSystem.wt (WeightSystem.indicatorBelow (combineProfiles L g g' τ ν τ')) η n 0 (levelCount2 β₀ η)) * Real.log q +
            K * h * n ^ 2 * (C * Real.log n + δ * Real.log x))
          (x ^ (-A))

end Field

section Reduction6

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

def reversedProfile (K s : ℕ) (ψ : ℕ → ℕ) : ℤ → ℕ := fun i =>
  if 0 ≤ i ∧ i + s + 1 ≤ K then ψ ((K : ℤ) - 1 - s - i).toNat else 0

open Classical in
def bucketWeight {N I : ℕ} (η : ℝ) (matrixBlock : Fin N → Fin I) (start : Fin N → ℕ)
    (ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ) (b : Fin I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ u =>
  ∑ ν ∈ Finset.univ.filter (fun ν => matrixBlock ν = b), shiftedStepFunction η (fun j => (ψ ν τ j : ℝ)) (start ν) u

open Classical in
def primeCorrelationStatement : Prop :=
  ∀ w₀ : ZeroEstimates.Field.Quantitative2.Setup2 L, ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 10 →
    ∃ (K₀ : ℕ) (C A : ℝ), ∀ a : ℝ, ∃ c : ℕ, ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ 1 / 50 → ∀ K : ℕ, (K : ℝ) * η = Real.log x →
    ∀ (w : ZeroEstimates.Field.Quantitative2.Setup2 L), w.toLocalExpansionData = w₀.toLocalExpansionData → ∀ (sc : InfiniteDepthScaling) (h : ℝ), FieldScaleHypotheses w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∀ (N I : ℕ) (matrixBlock : Fin N → Fin I), (N : ℝ) ≤ x ^ a → (I : ℝ) ≤ x ^ a →
      (∀ b, ((Finset.univ.filter fun ν => matrixBlock ν = b).card : ℝ) ≤ x) →
    ∀ (start num : Fin N → ℕ) (ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ ν τ j, ψ ν τ j ≤ num ν) → (∀ ν, (num ν : ℝ) ≤ x) →
      (∀ ν τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ ν τ j = 0) →
      (∀ ν, (start ν : ℝ) * η + β₀ ≤ Real.log x) →
      (∀ ν ν', ν ≠ ν' → matrixBlock ν = matrixBlock ν' → ∀ τ, (∃ j, ψ ν τ j ≠ 0) → (∃ j, ψ ν' τ j ≠ 0) →
        (start ν : ℝ) * η + β₀ < start ν' * η ∨ (start ν' : ℝ) * η + β₀ < start ν * η) →
    ∀ D : ℝ, ∀ J : ∀ ν : Fin N, w.VanishingWeightsFamily sc ((fun _ => q) ν) fun τ' =>
        WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (reversedProfile K (start ν) (ψ ν τ'))) h η,
      conjugateBoxSumApprox w J (x ^ a) D (x ^ (-A)) →
      ∑ b, primeShiftCorrelation (frobeniusShare L) K₀ (Real.log x) (bucketWeight L η matrixBlock start ψ b) ≤
        D / (h * x) - Real.log q * ∑ b, dampedMass (Real.log x) (bucketWeight L η matrixBlock start ψ b) +
          ∑ b, (dampedMass (Real.log x) (bucketWeight L η matrixBlock start ψ b) *
              mass2 (Real.log x) (bucketWeight L η matrixBlock start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * dampedMass (Real.log x) (bucketWeight L η matrixBlock start ψ b)) +
          C * ∑ ν, (num ν : ℝ) ^ 2 * Real.exp (-((start ν : ℝ) * η)) + I / Real.sqrt x

end Reduction6

end ZetaTheory
