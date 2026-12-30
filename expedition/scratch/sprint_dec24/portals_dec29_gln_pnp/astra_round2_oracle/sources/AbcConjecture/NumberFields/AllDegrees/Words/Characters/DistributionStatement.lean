import AbcConjecture.NumberFields.AllDegrees.Words.Characters.Statement
import AbcConjecture.NumberFields.AllDegrees.WittPointCorrespondence

noncomputable section
namespace AbcNumberFields.DegreeFree.Words.Chars
open AbcFoundations.WittJets.WittPolynomials AbcNumberFields.DegreeFree

def DistributionsWithCharacters : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ), IsArtinHasseCoeff p c → ∃ π : ∀ N : ℝ, O (AbcFoundations.JetTheory.Kb p) dep →ₗ[AbcFoundations.JetTheory.Kb p] TruncatedDistribution p dep (AbcFoundations.JetTheory.Kb p) N,
    Dist p dep (AbcFoundations.JetTheory.Kb p) π (ePt p dep c (AbcFoundations.JetTheory.Kb p)) ∧
      ∀ y : ι → Witt p, IsFat π (character dep c (AbcFoundations.JetTheory.Kb p) y) y

end AbcNumberFields.DegreeFree.Words.Chars
