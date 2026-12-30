module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Directions

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal
open AbcNumberFields.V.Four
open Fintype (card)

theorem genericWitnessOf_of (hslope : DerivationSlope) (hroots : RootsSpecialise) (hspan : SpanningDirectionsOf)
    (htan : TangentialDirectionsOf) (hint : IntegralDirectionsOf) : GenericWitnessOf := by
  intro place duals ext a G G' hstep hdeg γ σ Ω _ _ _ _ _ _ s r g 𝒮 ρ e c t ϑ hcard hsize hvalid hreg hind
  obtain ⟨κ, hc, D, hfg, hsp⟩ := hspan duals hslope γ σ Ω s r 𝒮 c t ϑ hreg hind
  have hs : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  choose q hq using fun b => hint place duals ext hslope hroots a G G' hstep hdeg γ σ Ω s r g 𝒮 ρ c κ hc (D b) hfg
    hs hcard hsize
  refine ⟨fun b k => (D b ⟨c k, hc k⟩ : Ω), q, t, ϑ, fun b I l k => (hq b).1 I l k, hreg, hsp, ?_⟩
  intro S' _ _ t' ϑ' _ hreg' b
  exact ⟨htan duals ext hslope hroots γ σ Ω s r 𝒮 ρ e c κ hc (D b) hfg hvalid S' t' ϑ' hreg',
    fun I y hI hv l => (hq b).2 S' t' ϑ' hreg' I y hI hv l⟩

end AbcNumberFields.Extra.Towers.Normal
