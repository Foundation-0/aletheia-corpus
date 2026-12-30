import AbcConjecture.NumberFields.HeightInequalities.Points.NormalFields.Statements

noncomputable section
namespace AbcNumberFields.Extra.Points.NormalFieldsOf
open MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open AbcVojtaHyperbolicity (ht)
open Fintype (card)

theorem smallWitness : SmallWitness := by
  intro hS F γ σ ι κ _ _ _ _ _ _ _ s r n M 𝒮 ρ c Y hι hY hW hsol
  obtain ⟨E, _, _, _, y, hdeg, hht, hy⟩ := hS γ ι κ F M M Y c hι hY hsol
  obtain ⟨z, q, t₀, ϑ₀, hw, hz, hq⟩ := hW E (algebraMap F E ∘ c) y hy
  classical
  refine ⟨E, inferInstance, inferInstance, inferInstance, Finset.univ.image y, z, q, t₀, ϑ₀, hw, hdeg,
    Finset.card_image_le.trans (by simpa using hι), ?_, ?_, ?_⟩
  · simpa using hht
  · intro b k
    obtain ⟨l, hl⟩ := hz b k
    exact Finset.mem_image.2 ⟨l, Finset.mem_univ l, hl⟩
  · intro b I l k α
    simpa using hq b I l k α

end AbcNumberFields.Extra.Points.NormalFieldsOf
