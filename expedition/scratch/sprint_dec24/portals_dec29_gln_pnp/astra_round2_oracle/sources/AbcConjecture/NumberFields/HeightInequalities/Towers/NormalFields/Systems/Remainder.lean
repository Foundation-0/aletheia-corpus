module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Statements
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.RootsVanish

@[expose] public section

namespace AbcNumberFields.Extra.Towers.Normal.Systems
open Polynomial

theorem rootRemainder : RootRemainder := by
  intro R _ _ W f hW
  refine ⟨RootsVanish.modByMonic_pow_eq_zero hW, fun h K _ _ ϑ hϑ => ?_⟩
  rw [modByMonic_eq_zero_iff_dvd hW] at h
  obtain ⟨q, hq⟩ := h
  have h2 : aeval ϑ f ^ W.natDegree = 0 := by
    rw [← map_pow, hq, map_mul, hϑ, zero_mul]
  exact pow_eq_zero_iff'.mp h2 |>.1

end AbcNumberFields.Extra.Towers.Normal.Systems
