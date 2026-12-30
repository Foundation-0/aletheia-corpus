import AbcConjecture.NumberFields.AllDegrees.Words.Correspondence.Statement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointDictionary
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcFoundations.WittJets.WittPolynomials AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb ResData)

theorem situationsExistOf : SituationsExistOf := by
  intro hChar hMod hTorsionTowerFrameStatement hBlock hHead hMob hLen hPre ι _ _ dep p _ _ W n ζ ξ κ l E P ok hcut s hp hdep hcont
    hunif
  obtain ⟨d, D, m, hm⟩ := hMob dep p W n ζ ξ κ l E P s hMod hBlock hp hdep hcont hunif ok
  obtain ⟨h, χ, hfat, htr⟩ := hHead dep p W.M κ d.geo P D m hChar ok hcut
  refine ⟨d, D, m, h, fun y hy T hT => ⟨fun a => ?_, ?_⟩⟩
  · exact hLen dep p W n ζ ξ κ l E d P hTorsionTowerFrameStatement hcont ok _ T a hT
  · obtain ⟨x, hx⟩ := hPre dep p D y
    exact ⟨x, χ y, hfat y, htr x y hx, fun d' a ha => hm y hy x hx T hT d' a ha⟩

end AbcNumberFields.DegreeFree.Words.WittPointDictionary
