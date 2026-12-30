import AbcConjecture.NumberFields.AlgebraicPoints.VojtaDual.Constants
import AbcConjecture.NumberFields.AlgebraicPoints.VojtaDual.Threshold
import AbcConjecture.NumberFields.AlgebraicPoints.VojtaDual.FixedLevels

namespace AbcNumberFields.Points
open AbcNumberFields.V AbcNumberFields.V.Four VojtaDual

theorem vojtaDualOf : VojtaDualOf := by
  intro hSL hFL hsum hcount hyp247 hKerLeaf hyp145 hyp251 hyp97 hyp162 hyp261 hFRT g P T m k N f 𝒞 p s hdual hPB h𝒞 _ hps
    F _ _ y hy
  obtain ⟨hfair, -, hlaws⟩ := hFL (g + 1)
  obtain ⟨-, -, -, hstep⟩ := hlaws (fair (g + 1)) hfair
  have hKM := hKerLeaf (g + 1) _ _ (hstep 0 _ fun _ => le_rfl)
  have h12 := hstep 1 _ fun _ => le_rfl
  have hPC := hyp247 (g + 1) _ _ h12
  have h23 := hstep 2 _ fun _ => le_rfl
  have hm : m ≤ g := by have := h𝒞.1; omega
  obtain ⟨hgG, hGG, hEC, hC⟩ := numbers_le hFL hm
  exact vojtaDual_of_levels hsum hcount (hyp251 (g + 1) _ _ h23 hPC (hyp145 (g + 1) _ _ h12 hKM))
    (hyp97 (g + 1) _ _ h23 hPC) (hyp162 _ (g + 1) _ _ h23 hPC (hyp261 hSL _ hFRT)) hdual hPB h𝒞 hps F hy
    (by have := hPB.1; omega) hgG hGG hEC (threshold_nonneg hSL F _) fun R hR => add_le_threshold hSL F (hC R hR)

end AbcNumberFields.Points
