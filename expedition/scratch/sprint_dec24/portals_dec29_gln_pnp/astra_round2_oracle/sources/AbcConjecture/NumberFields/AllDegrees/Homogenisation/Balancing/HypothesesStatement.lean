import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog.Balance
open AbcFoundations MvPolynomial NumberField UniformInequality

def BalanceSizes : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ)
    (U V : Fin s → 𝓞 F), 0 < J → Real.log (9 * placeRadius F) ≤ J / 4 →
    (∀ l, lh (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, lh (U j) ≤ lh (z (u j)) + Real.log (9 * placeRadius F) ∧
      lh (V j) ≤ lh (z (u j)) + Real.log (9 * placeRadius F)) →
    ∀ l, lh (balancedLetterPoint z U V l) ≤ balancedWeight τ l * (2 * J) ∧ balancedWeight τ l ≤ 1 / 4

def BalanceSlow : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (s k Q Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (U V m : Fin s → 𝓞 F), 1 ≤ k → Q' ≤ Q → 0 < J →
    (∀ i, SlowOver k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j : Fin s, m j * z (u j) = U j * V j ∧ (Q' : ℝ) * lh (m j) ≤ 2 * J) →
    ∀ i, SlowOver (balancedDegreeBound k) Q' (2 * J) (balancedRelation ρ u m i) ∧ eval (balancedLetterPoint z U V) (balancedRelation ρ u m i) = 0

def BalanceStages : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s k : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ)
    (γ : ℕ → ℝ) (M : 𝓞 F) (U V m : Fin s → 𝓞 F), 1 ≤ k → s ≤ k → 0 < J →
    k * Real.log (9 * placeRadius F ^ 2) ≤ J →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) →
    M ≠ 0 → logNorm M ≤ k * J →
    (∀ j : Fin s, m j ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U j : F) ≤ 3 * ‖φ (U j)‖) ∧
      logNorm (z (u j)) ≤ logNorm (U j) ∧ logNorm (m j) ≤ Real.log (9 * placeRadius F ^ 2)) →
    (∀ j < s, g j ≤ balancedDegreeBound k ∧
      (∀ φ : F →+* ℂ, house ((balancedLetterPoint z U V (balancedPlace u s j) : 𝓞 F) : F) ≤
        3 * ‖φ ((balancedLetterPoint z U V (balancedPlace u s j) : 𝓞 F) : F)‖) ∧
      0 ≤ γ j / 2 ∧ γ j / 2 + 1 / (balancedDegreeBound k : ℝ) ≤ g j * (logNorm (balancedLetterPoint z U V (balancedPlace u s j)) / (2 * J))) ∧
    M * ∏ j, m j ≠ 0 ∧ logNorm (M * ∏ j, m j) ≤ (balancedDegreeBound k : ℝ) * (2 * J)

end AbcNumberFields.DegreeFree.Homog.Balance
