module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.LowDegreeDistributions
public import AbcConjecture.Foundations.WittJets.WittPolynomials.GeneratorLift

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials
open MvPolynomial

theorem head (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (K : Type) [Field K]
    [CharP K p] [Infinite K] : ∃ π e, Dist p dep K π e ∧ ∀ (E : Type) [Ring E] [Algebra K E] (D : ℕ)
      (t : Mon (blockOrder dep) →₀ E), IsRep p K t → (∀ I (β : Var dep), p ^ (D + β.1.2 + 1) ≤ tw p I β → t I = 0) →
      ∃ ϱ ν, Lift p K D t e ϱ ν := by
  obtain ⟨c, hc⟩ := exists_isArtinHasseCoeff (p := p)
  obtain ⟨π, hπ⟩ := exists_dist (dep := dep) hc K
  exact ⟨π, _, hπ, fun E _ _ D t ht hcut => exists_lift hc D ht hcut⟩

end AbcFoundations.WittJets.WittPolynomials
