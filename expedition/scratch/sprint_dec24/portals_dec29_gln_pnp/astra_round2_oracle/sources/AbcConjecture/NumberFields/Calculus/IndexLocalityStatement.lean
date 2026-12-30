import AbcConjecture.NumberFields.Calculus.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

def C1f : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (y y' : ι → ℤ)
    (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) → T ⊆ T' →
  indGt dep (JetTheory.Kb p) (auxiliaryPoint p (JetTheory.Kb p) y) (towerIndicator T) θ ≤
    indGt dep (JetTheory.Kb p) (auxiliaryPoint p (JetTheory.Kb p) y') (towerIndicator T') θ

end AbcNumberFields.BlockC
