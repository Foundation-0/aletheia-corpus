import AbcConjecture.NumberFields.HeightInequalities.Points.NormalFields.Statements

noncomputable section
namespace AbcNumberFields.Extra.Points.NormalFieldsOf
open MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open AbcNumberFields.Relative (At height HasNormalFields Normal)
open AbcVojtaHyperbolicity (ht)
open Fintype (card)
open AbcNumberFields.Extra.Towers.Normal.NormalFields AbcNumberFields.Extra.Towers.Normal.NormalFields.Quotients

private theorem quotOfSize_comp' {τ τ' K : Type} [CommRing K] {g : ℕ} {w : τ → K} (f : τ' → τ) {v : K}
    (h : QuotOfSize g (w ∘ f) v) : QuotOfSize g w v := by
  obtain ⟨p, q, hp, hq, hne, heq⟩ := h
  refine ⟨rename f p, rename f q, BoundedLaws.bounded_rename hp f, BoundedLaws.bounded_rename hq f, ?_, ?_⟩
  · rwa [aeval_rename]
  · rwa [aeval_rename, aeval_rename]

theorem fieldsOfDirections (h₁ : MulLogSlope) (h₂ : NormalOfDirections) : FieldsOfDirections := by
  intro a G G' hstep F γ σ _ _ _ _ _ r g 𝓛 c₀ x V A ha hAt ρ hρ 𝒮 c t ϑ Λ₀ Λ htx hSz hΛ₀ hΛ hc hreg hcoord hq hAsl
    z' hz' hspan hdirs
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hsize := size_le hstep g (card γ) (card σ) r 𝓛.s hSz.1 hs ha
  refine ⟨γ ⊕ (Fin (card σ) × γ), inferInstance, Sum.elim c fun p => z' p.1 p.2, card σ,
    fun b l => x l * 𝒮.logSlope c t ϑ (Sum.elim (z' b) 0) l, ?_, ?_, le_rfl, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact hsize.2
  · rintro (k | ⟨b, k⟩)
    · exact hc k
    · exact (hz' b k).trans hΛ
  · intro b l
    set w : (γ ⊕ Fin (card σ) × γ) ⊕ (σ ⊕ Fin r) → F := Sum.elim (Sum.elim c fun p => z' p.1 p.2) x with hw
    have hφ : w ∘ Sum.elim (fun k => .inl (.inl k)) (fun j => .inr (.inl (𝓛.e j))) = Sum.elim c t := by
      funext k
      rcases k with k | j
      · rfl
      · simp [hw, htx]
    have hϑ : QuotOfSize (G g) w ϑ := by
      refine quotOfSize_comp' (Sum.map Sum.inl id) ?_
      convert hq using 2
      funext k
      rcases k with k | j <;> rfl
    have hm := h₁ F γ σ _ 𝓛.s r 𝒮 c t ϑ (z' b) l w (G g) _ hφ (fun k => .inl (.inr (b, k))) rfl (.inr l)
      hSz.2.1 hSz.2.2.1 (hSz.2.2.2.1 l) hϑ hreg
    exact quotOfSize_mono hsize.1 hm
  · refine h₂ F γ σ r 𝓛 c₀ x V A hAt ρ hρ 𝒮 c t ϑ htx hcoord hAsl z' Λ (hΛ₀.trans hΛ) hspan fun b => ?_
    refine ⟨(hdirs b).1, fun I v hI hv l => ⟨((hdirs b).2 I v hI hv l).1, fun w hw => ?_⟩⟩
    exact (((hdirs b).2 I v hI hv l).2 w hw).trans (Real.exp_le_exp.mpr hΛ)

end AbcNumberFields.Extra.Points.NormalFieldsOf
