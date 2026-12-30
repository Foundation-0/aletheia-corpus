import AbcConjecture.NumberFields.AllDegrees.Words.Correspondence.Statement
import AbcConjecture.NumberFields.LiouvilleRule.WordsAndMirrors

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointDictionary
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcFoundations.WittJets.WittPolynomials AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb ResData)

theorem letterPairs : LetterPairs := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P ok hcut D m h s σ k V y a hZ hM hC hdep hA hN hΔ ha hY
  cases a with
  | t v T θ =>
    obtain ⟨i, hi⟩ := ha.1
    have hT : (above dep T).Nonempty := ⟨⟨(i, 0), (hdep i).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    refine .inl ⟨y v, T, pointSteps ξ E (fun j => (WittVector.frobenius)^[dep j - 1] (y v j)) T, θ * P.N, hT,
      hY v T θ rfl hT, ?_, rfl⟩
    exact hM dep p W n ζ ξ κ l E d P s σ hC ⟨⟨(i, 0), (hdep i).1⟩⟩ hA hN hΔ _ T θ
  | c ω γ =>
    obtain ⟨i, hi⟩ := ha.2.1
    refine .inr (.inr ⟨ω, γ * P.N, ha.1, ⟨⟨(i, 0), (hdep i).1⟩, hi⟩, ?_, rfl⟩)
    rw [G.mapPt, (hZ dep p W n ζ ξ κ l E hC d.unif σ s).2.2.2 ω γ]
    exact G.ScaleWordMirrors.val_c d ⟨⟨(i, 0), (hdep i).1⟩⟩ hA hN hΔ ω γ

end AbcNumberFields.DegreeFree.Words.WittPointDictionary
