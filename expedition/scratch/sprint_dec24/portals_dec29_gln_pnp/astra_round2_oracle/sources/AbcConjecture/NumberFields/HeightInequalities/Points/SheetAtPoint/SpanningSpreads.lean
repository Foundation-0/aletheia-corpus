import AbcConjecture.NumberFields.HeightInequalities.Points.SheetAtPoint.Statements.MinimalSheetSpanning
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SpanningSpreads

noncomputable section
namespace AbcNumberFields.Extra.Points.ComponentAtPointOf
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.V.Four.SheetAtPointParts
open AbcNumberFields.Extra.Towers.Normal.SpanningSpreads
open Fintype (card)

theorem spanningSpreadsOverOf : SpanningSpreadsOverOf := by
  intro hgv a G hG hnorm F γ σ _ _ _ _ _ s r g 𝒮 ρ c t ϑ H K _ _ T Θ hcard hsize hH hc hreg hT hroot hmin E _ _ z
    t₀ ϑ₀ h hz hreg₀ hspan₀
  set d : Fin (card σ) × γ → F := fun p => z p.1 p.2
  set cF : γ ⊕ (Fin (card σ) × γ) → F := Sum.elim c d with hcF
  have hmap : ∀ (S : Type) [CommRing S] [Algebra F S], algebraMap F S ∘ cF =
      Sum.elim (algebraMap F S ∘ c) fun p : Fin (card σ) × γ => algebraMap F S (z p.1 p.2) := by
    intro S _ _
    rw [hcF, Sum.comp_elim]
    rfl
  obtain ⟨J, hJ⟩ := (spanning_iff 𝒮 hreg₀ _).1 hspan₀
  have hE : evalRoot (algebraMap F E ∘ cF) t₀ ϑ₀ (minorPoly 𝒮 J) ≠ 0 := by
    rw [hmap E]
    exact (evalRoot_minorPoly 𝒮 _ (fun b k => algebraMap F E (z b k)) t₀ ϑ₀ J).trans_ne hJ
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have hWK : evalRoot (algebraMap F K ∘ cF) T Θ W' = 0 := by
    rw [hmap K, evalRoot_map_rename]
    exact hroot
  have hminK : FrameModel.IsMinimal (algebraMap F K ∘ cF) T Θ W' := hmin _ d
  have hWE : evalRoot (algebraMap F E ∘ cF) t₀ ϑ₀ W' = 0 := by
    rw [hmap E, evalRoot_map_rename]
    exact hreg₀.1
  have hK : evalRoot (algebraMap F K ∘ cF) T Θ (minorPoly 𝒮 J) ≠ 0 := fun h0 =>
    hE (hgv F _ (Fin s) K E cF T Θ W' (minorPoly 𝒮 J) hT (𝒮.monic.map _) hminK hWK h0 t₀ ϑ₀ hWE)
  have hfair := minor_size_bound_le_fair (g := g) (show card σ ≤ a by omega)
  have hGg := hG.2 g
  have hγ := hsize.1
  have hcardγ : card (γ ⊕ (Fin (card σ) × γ)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_left (card σ) hγ
    omega
  have hWb : BoundedPoly (G g) W' := boundedPoly_mono (by nlinarith) (boundedPoly_map_rename _ hsize.2.1)
  have hfb : BoundedPoly (G g) (minorPoly 𝒮 J) := boundedPoly_mono (by omega) (boundedPoly_minorPoly 𝒮 hsize J)
  have hH' : 1 ≤ H + |h| := by linarith [abs_nonneg h]
  have hc' : ∀ k, ht (cF k) ≤ H + |h| := by
    rintro (k | p)
    · exact (hc k).trans (by linarith [abs_nonneg h])
    · exact (hz p.1 p.2).trans (by linarith [le_abs_self h])
  have hWQ : evalRoot cF t ϑ W' = 0 := by
    rw [hcF, evalRoot_map_rename]
    exact hreg.1
  rcases hnorm F _ s (G g) W' (minorPoly 𝒮 J) cF (H + |h|) K T Θ t ϑ hcardγ (𝒮.monic.map _) hWb hfb hH' hc' hT hWK
    hminK hK hWQ with hrel | hne
  · left
    rwa [← Function.iterate_succ_apply G 3 g] at hrel
  · right
    exact (spanning_iff 𝒮 hreg _).2 ⟨J, (evalRoot_minorPoly 𝒮 c z t ϑ J).symm.trans_ne hne⟩

end AbcNumberFields.Extra.Points.ComponentAtPointOf
