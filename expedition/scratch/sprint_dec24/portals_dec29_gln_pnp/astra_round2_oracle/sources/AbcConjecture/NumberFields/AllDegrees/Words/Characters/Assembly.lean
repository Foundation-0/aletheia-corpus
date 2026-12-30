import AbcConjecture.NumberFields.AllDegrees.Words.Characters.DistributionStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Words.Chars
open AbcFoundations.WittJets.WittPolynomials AbcNumberFields.DegreeFree

theorem charactersExist_of (hF : DistributionsWithCharacters) (hL : LiftAtPoints) : CharactersExist := by
  intro p _ ι _ _ dep
  obtain ⟨c, hc⟩ := exists_isArtinHasseCoeff (p := p)
  obtain ⟨π, hπ, hfat⟩ := hF p dep c hc
  refine ⟨π, ePt p dep c (AbcFoundations.JetTheory.Kb p), character dep c (AbcFoundations.JetTheory.Kb p), hπ, hfat, ?_⟩
  intro A _ _ D t ht hcut
  obtain ⟨ϱ, ν, hl, htr⟩ := hL p dep (AbcFoundations.JetTheory.Kb p) c hc A D t ht hcut
  exact ⟨ϱ, ν, hl, fun x y hxy => htr x y hxy⟩

end AbcNumberFields.DegreeFree.Words.Chars
