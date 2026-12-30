import AbcConjecture.NumberFields.HeightInequalities.Points.NormalFields.Statements

noncomputable section
namespace AbcNumberFields.Extra.Points.NormalFieldsOf
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open Fintype (card)

namespace SolubleOrExceptional

theorem exceptional_of_algebraMap {F Ω ι : Type} [Field F] [Field Ω] [Algebra F Ω] {e : ℕ} {t : ι → F}
    (h : Exceptional e (algebraMap F Ω ∘ t)) : Exceptional e t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap F Ω).injective ?_⟩
  rw [map_zero, ← aeval_algebraMap_apply]
  exact hz

theorem soluble_rename_iff {γ β ι κ Ω : Type} [Field Ω] (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ ⊕ β → Ω) :
    Chevalley.Soluble (fun i => rename (Sum.map Sum.inl id) (Y i)) c ↔ Chevalley.Soluble Y (c ∘ Sum.inl) := by
  unfold Chevalley.Soluble
  simp only [aeval_rename, Sum.elim_comp_map, Function.comp_id]

end SolubleOrExceptional

open SolubleOrExceptional in
theorem solubleOrExceptional : SolubleOrExceptional := by
  intro hT a G G' hstep hGW hVS F γ σ ι κ _ _ _ _ _ _ _ s r g e 𝒮 ρ c ϑ x Y ha hSz hval hreg hcoord hι hYb hW
  have hG : ∀ b, b + 2 ≤ G b := AbcNumberFields.Extra.Towers.Normal.NormalFields.add_two_le hstep.1
  have h2 : G (G g) ≤ G (G (G g)) := (Nat.le_add_right _ 2).trans (hG _)
  obtain ⟨κ', _, V', hV'b, hV'⟩ := hVS γ σ s r (G g) 𝒮 ρ e ha hSz
  have hγm : card (γ ⊕ Bool) ≤ G (G (G g)) := by
    have := hSz.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG (G g)
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ κ' (G (G (G g))) (G (G (G g))) V'
    (fun i => rename (Sum.map Sum.inl id) (Y i)) hγm hι
    (fun i => BoundedLaws.bounded_mono h2 (hV'b i))
    (fun i => BoundedLaws.bounded_rename (hYb i) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, hreg', hco⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, ϑ₀, hw⟩ := hGW γ σ Ω s r (G g) 𝒮 ρ e (c' ∘ Sum.inl) (t' ∘ e) (c' (.inr true))
        ha hSz hvalid hreg' (by rw [hco]; exact hind)
      exact (soluble_rename_iff Y c').2 (hW Ω (c' ∘ Sum.inl) z q t₀ ϑ₀ hw))
  obtain ⟨y₀, hy₀⟩ := (hV' F (x ∘ Sum.inl) c ϑ).2 ⟨hval, hreg, by
    show 𝒮.coord c (fun i => x (.inl (e i))) ϑ ∘ Sum.inl = x ∘ Sum.inl
    rw [hcoord]⟩
  suffices h : ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra F Ω],
      Exceptional (2 ^ G' g) (x ∘ Sum.inl) ∨ Chevalley.Soluble Y (algebraMap F Ω ∘ c) from
    h (AlgebraicClosure F)
  intro Ω _ _ _ _
  have hzero : ∀ i, aeval (Sum.elim (algebraMap F Ω ∘ (x ∘ Sum.inl))
      (algebraMap F Ω ∘ Sum.elim c fun b => cond b ϑ y₀)) (V' i) = 0 := by
    intro i
    rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]
  rcases hT' Ω _ _ hzero with hexc | hsol
  · have hF := exceptional_of_algebraMap hexc
    have hle := AbcNumberFields.Extra.Towers.Normal.NormalFields.transferSize_le hstep g
    exact Or.inl (AbcNumberFields.Extra.Towers.Normal.NormalFields.exceptional_mono hle hF)
  · have hY := (soluble_rename_iff Y _).1 hsol
    rw [Function.comp_assoc, Sum.elim_comp_inl] at hY
    exact Or.inr hY

end AbcNumberFields.Extra.Points.NormalFieldsOf
