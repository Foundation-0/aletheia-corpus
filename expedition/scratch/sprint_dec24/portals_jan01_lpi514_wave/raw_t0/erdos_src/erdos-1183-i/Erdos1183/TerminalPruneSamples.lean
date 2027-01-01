import Erdos1183.TerminalPruneTest

/-! Nested representatives. A quote on exactly g fair symbols
among exactly w distinct full symbols suffices for arbitrary supports. -/

namespace Erdos1183.Terminal.Run
open Finset Law
open scoped Classical
noncomputable section

variable {β γ Ω : Type*} [Fintype Ω] {μ : Law Ω} {B : Set Ω}
variable {G : ℤ → β} {W : ℤ → γ} {A T : Finset ℕ} {X : Ω → Finset ℕ}
variable {g w s : ℕ} {b : ℝ}

theorem representatives (K : ℤ → γ) (T : Finset ℕ) :
    ∃ R ⊆ T, Set.InjOn (fun x : ℕ => K x) ↑R ∧
      R.image (fun x : ℕ => K x) = T.image (fun x : ℕ => K x) := by
  let f (x : ℕ) := K x
  obtain ⟨R,hr,hi,he⟩ := ((T : Set ℕ).surjOn_image f).exists_subset_injOn_image_eq
  lift R to Finset ℕ using T.finite_toSet.subset hr
  exact ⟨R,by exact_mod_cast hr,hi,coe_injective (by simpa using he)⟩

theorem ReadSize.select (h : ReadSize G W A s g w T)
    (hr : ∀ x y : ℕ, W x = W y → G x = G y) (hg : g ≤ w) :
    ∃ Y ⊆ T, Y.card = w ∧ Set.InjOn (fun x : ℕ => W x) ↑Y ∧
      ∃ Z ⊆ Y, Z.card = g ∧ Set.InjOn (fun x : ℕ => G x) ↑Z := by
  obtain ⟨R,hR,hi,he⟩ := representatives W T
  have hw : w ≤ R.card := by
    rw [← card_image_of_injOn hi,he]
    exact h.full
  have hp : T.image (fun x : ℕ => G x) ⊆ R.image (fun x : ℕ => G x) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hx' := mem_image_of_mem (fun y : ℕ => W y) hx
    rw [← he] at hx'
    obtain ⟨y,hy,hy'⟩ := mem_image.mp hx'
    exact mem_image.mpr ⟨y,hy,hr _ _ hy'⟩
  obtain ⟨F,hF,hf,hf'⟩ := representatives G R
  have hh : g ≤ F.card := by
    rw [← card_image_of_injOn hf,hf']
    exact h.fair.trans (card_le_card hp)
  obtain ⟨Z,hZ,hz⟩ := exists_subset_card_eq hh
  obtain ⟨Y,hy,hY,hc⟩ := exists_subsuperset_card_eq (hZ.trans hF) (hz.le.trans hg) hw
  exact ⟨Y,hY.trans hR,hc,hi.mono (coe_subset.mpr hY),Z,hy,hz,hf.mono (coe_subset.mpr hZ)⟩

theorem quote_of_samples (hr : ∀ x y : ℕ, W x = W y → G x = G y) (hg : g ≤ w)
    (hp : ∀ Y ⊆ A, Y.card = w → Set.InjOn (fun x : ℕ => W x) ↑Y →
      ∀ Z ⊆ Y, Z.card = g → Set.InjOn (fun x : ℕ => G x) ↑Z →
        μ.P {ω | ω ∈ B ∧ Y ⊆ X ω} ≤ b) :
    Quote μ B X G W A s g w b := by
  intro T ht
  obtain ⟨Y,hy,hc,hi,Z,hz,hc',hi'⟩ := ht.select hr hg
  refine (μ.P_mono ?_).trans (hp Y (hy.trans ht.inside) hc hi Z hz hc' hi')
  exact fun _ h => ⟨h.1,hy.trans h.2⟩

end
end Erdos1183.Terminal.Run
