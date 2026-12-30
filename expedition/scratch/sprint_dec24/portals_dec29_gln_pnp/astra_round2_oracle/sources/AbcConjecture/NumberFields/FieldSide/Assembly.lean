import AbcConjecture.NumberFields.FieldSide.LetterMap
import AbcConjecture.NumberFields.UniformInequality.RelationBounds

namespace AbcNumberFields.F
open NumberField Module AbcNumberFields.UniformInequality

theorem oneLeLogDisc : OneLeLogDisc := fun F _ _ => AbcNumberFields.UniformInequality.one_le_logDiscriminantSize F

theorem five_le_fieldStageConst (d r : ℕ) : (5 : ℝ) ≤ fieldStageConst d r := by
  have h1 : 1 ≤ (d + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos d)
  have h : 5 ≤ fieldStageConst d r := by
    simp only [fieldStageConst, bezoutConst]
    nlinarith [h1, Nat.zero_le ((d + 1) * r ^ 4)]
  exact_mod_cast h

theorem fieldStage_of_bounded (hLD : OneLeLogDisc) (hBd : Bounded) (hLet : Letters) : FieldStage fieldStageConst := by
  intro F _ _ d r hd hr δ x hδ0 hδ1 _ _ hgap norms_le_uniformBound
  subst hd
  have hl : 1 ≤ lD F := hLD F
  have h5 : (5 : ℝ) ≤ fieldStageConst (finrank ℚ F) r * lD F :=
    le_trans (five_le_fieldStageConst _ r) (le_mul_of_one_le_right (by positivity) hl)
  obtain ⟨X, hX0, hX1, hXw, hxX, hXg⟩ := hBd F x δ hδ0.le hδ1 hgap (le_trans h5 norms_le_uniformBound)
  obtain ⟨z, hz⟩ := hLet F r hr (δ / 2 ^ (finrank ℚ F + 2)) X hX0 hX1 hXw hXg (le_trans norms_le_uniformBound hxX)
  exact ⟨AbcVojtaHyperbolicity.ht X, z, hxX, hz⟩

theorem letterSizes_of (hRel : LetterRelations) (hU : LetterUpper) (hL : LetterLower) : LetterSizes := by
  intro F _ _ r hr δ X R hRB hg norms_le_uniformBound
  obtain ⟨hall, hbigs, hunit, hsmall⟩ := hU F r hr X R hRB norms_le_uniformBound
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := hL F r hr δ X R hRB hg norms_le_uniformBound
  exact ⟨hRel F r R, ⟨hc, hm⟩, hall, hbigs, hunit, hsmall, hnc, hlo, hhi⟩

theorem letters_of_formPointData_letterSizes (hR : FormPointDataExists) (hS : LetterSizes) : Letters := by
  intro F _ _ r hr δ X hX0 hX1 hXw hg norms_le_uniformBound
  obtain ⟨R, hRB⟩ := hR F r hr X hX0 hX1 hXw
  exact ⟨letterMap R, hS F r hr δ X R hRB hg norms_le_uniformBound⟩

theorem fieldStage_of (hLh : HouseCalculus) (hMk : MinkowskiUpper) (hHF : HeightFraction) (hRad : RadicalBound)
    (hSo : Sorting) (hBz : Bezout) (hHL : HeightLaws) (hPN : PsiRadical) (hPC : PsiComplex) (hRel : LetterRelations)
    (hPH : PsiHeightOf) (hBd : BoundedOf) (hRep : RepresentativeOf) (hSp : SplitOf) (hNU : NearUnitOf)
    (hRaw : RepresentativeElementsOf) (hSU : LetterUpperOf) (hSL : LetterLowerOf) : FieldStage fieldStageConst :=
  fieldStage_of_bounded oneLeLogDisc (hBd (hPH hHL) hPN hPC)
    (letters_of_formPointData_letterSizes (hRaw (hRep hMk hHF hLh) hRad (hSp hSo hMk hLh) (hNU hMk hLh) hBz) (letterSizes_of hRel (hSU hLh) (hSL hLh)))

end AbcNumberFields.F
