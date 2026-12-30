import AbcConjecture.NumberFields.Calculus.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

def C2 : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], gridSizeBound d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : O K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ weightedDegreeLE p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ gridSizeBound d n M) →
        Q ∈ indGt dep K (auxiliaryPoint p K fun l => eval ω (Ξ l)) (towerIndicator T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ indGt dep K (auxiliaryPoint p K fun l => eval z (Ξ l)) (towerIndicator T) θ'

def C2b : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → iteratedQuadraticBound l M ≤ iteratedQuadraticBound l' M') ∧
  ∀ l M, iteratedQuadraticBound l M ≤ (8 * M + 8) ^ (3 ^ l)

end AbcNumberFields.BlockC
