import AbcConjecture.NumberFields.AllDegrees.WittCalculus.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Calc
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField BlockC
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

def GridSpanWith (B : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) (Witt p)) (e₀ : ℕ)
      (T : Finset ι) (N θ θ' : ℝ) (Q : O (JetTheory.Kb p) dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ weightedDegreeLE p dep (JetTheory.Kb p) 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ indGt dep (JetTheory.Kb p)
          (Pt.frob (fun l => n - dep l) fun l => eval (fun i => ((ω i : ℤ) : Witt p)) (Ξ l)) (towerIndicator T) (θ' + θ)) →
      ∀ z : Fin d → Witt p,
        Q ∈ indGt dep (JetTheory.Kb p) (Pt.frob (fun l => n - dep l) fun l => eval z (Ξ l)) (towerIndicator T) θ'

abbrev GridSpan : Prop := GridSpanWith gridSizeBound

end AbcNumberFields.DegreeFree.Calc
