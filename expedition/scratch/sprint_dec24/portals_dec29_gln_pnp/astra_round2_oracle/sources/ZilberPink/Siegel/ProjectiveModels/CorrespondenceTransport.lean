import Mathlib
import ZilberPink.Siegel.CommutativeAlgebraStatements
set_option autoImplicit false

namespace SiegelZilberPink.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {R : A → A → Prop}

private theorem Closed.subset_ambient {W : Set A} (hW : Closed X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private theorem img_mono {W W' : Set A} (h : W ⊆ W') : img R W ⊆ img R W' := by
  rintro τ' ⟨τ, hτ, hR⟩
  exact ⟨τ, h hτ, hR⟩

private theorem ZeroSetCorrespondence.reverse (h : ZeroSetCorrespondence X 𝓕 R) : ZeroSetCorrespondence X 𝓕 (flip R) where
  mem τ τ' hR := (h.mem τ' τ hR).symm
  left τ hτ := by
    obtain ⟨τ', hR⟩ := h.right τ hτ
    exact ⟨τ', hR⟩
  right τ' hτ' := by
    obtain ⟨τ, hR⟩ := h.left τ' hτ'
    exact ⟨τ, hR⟩
  fwd f hf := by
    obtain ⟨f', hf', hiff⟩ := h.bwd f hf
    exact ⟨f', hf', fun τ τ' hR => (hiff τ' τ hR).symm⟩
  bwd f' hf' := by
    obtain ⟨f, hf, hiff⟩ := h.fwd f' hf'
    exact ⟨f, hf, fun τ τ' hR => (hiff τ' τ hR).symm⟩

private theorem ZeroSetCorrespondence.mem_of_mem_img (h : ZeroSetCorrespondence X 𝓕 R) {W : Set A} (hW : Closed X 𝓕 W) {τ τ' : A}
    (hR : R τ τ') (hτ' : τ' ∈ img R W) : τ ∈ W := by
  obtain ⟨T, hT, rfl⟩ := hW
  obtain ⟨σ, hσ, hσR⟩ := hτ'
  refine ⟨(h.mem τ τ' hR).1, fun f hf => ?_⟩
  obtain ⟨f', -, hiff⟩ := h.fwd f (hT hf)
  exact (hiff τ τ' hR).2 ((hiff σ τ' hσR).1 (hσ.2 f hf))

private theorem ZeroSetCorrespondence.closed_img (h : ZeroSetCorrespondence X 𝓕 R) {W : Set A} (hW : Closed X 𝓕 W) :
    Closed X 𝓕 (img R W) := by
  obtain ⟨T, hT, rfl⟩ := hW
  refine ⟨{f' | f' ∈ 𝓕 ∧ ∃ f ∈ T, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)}, fun f' hf' => hf'.1, ?_⟩
  ext τ'
  constructor
  · rintro ⟨τ, hτ, hR⟩
    refine ⟨(h.mem τ τ' hR).2, ?_⟩
    rintro f' ⟨-, f, hf, hiff⟩
    exact (hiff τ τ' hR).1 (hτ.2 f hf)
  · rintro ⟨hτ', hvan⟩
    obtain ⟨τ, hR⟩ := h.right τ' hτ'
    refine ⟨τ, ⟨(h.mem τ τ' hR).1, fun f hf => ?_⟩, hR⟩
    obtain ⟨f', hf', hiff⟩ := h.fwd f (hT hf)
    exact (hiff τ τ' hR).2 (hvan f' ⟨hf', f, hf, hiff⟩)

private theorem ZeroSetCorrespondence.img_reverse_img (h : ZeroSetCorrespondence X 𝓕 R) {W : Set A} (hW : Closed X 𝓕 W) :
    img (flip R) (img R W) = W := by
  ext τ
  constructor
  · rintro ⟨τ', hτ', hR⟩
    exact h.mem_of_mem_img hW hR hτ'
  · intro hτ
    obtain ⟨τ', hR⟩ := h.left τ (hW.subset_ambient hτ)
    exact ⟨τ', ⟨τ, hτ, hR⟩, hR⟩

private theorem ZeroSetCorrespondence.subvariety_img (h : ZeroSetCorrespondence X 𝓕 R) {W : Set A} (hW : Subvariety X 𝓕 W) :
    Subvariety X 𝓕 (img R W) := by
  obtain ⟨hWc, ⟨τ, hτ⟩, hirr⟩ := hW
  refine ⟨h.closed_img hWc, ?_, fun Y Z hY hZ hYZ => ?_⟩
  · obtain ⟨τ', hR⟩ := h.left τ (hWc.subset_ambient hτ)
    exact ⟨τ', τ, hτ, hR⟩
  have hr := h.reverse
  have hcover : W ⊆ img (flip R) Y ∪ img (flip R) Z := by
    intro σ hσ
    obtain ⟨σ', hR⟩ := h.left σ (hWc.subset_ambient hσ)
    rcases hYZ ⟨σ, hσ, hR⟩ with hY' | hZ'
    · exact Or.inl ⟨σ', hY', hR⟩
    · exact Or.inr ⟨σ', hZ', hR⟩
  rcases hirr _ _ (hr.closed_img hY) (hr.closed_img hZ) hcover with hW' | hW'
  · left
    exact (img_mono hW').trans (hr.img_reverse_img hY).subset
  · right
    exact (img_mono hW').trans (hr.img_reverse_img hZ).subset

private theorem ZeroSetCorrespondence.chains_subset_chains_img (h : ZeroSetCorrespondence X 𝓕 R) (W : Set A) :
    chains X 𝓕 W ⊆ chains X 𝓕 (img R W) := by
  rintro n ⟨c, hc, hsub⟩
  refine ⟨fun i => img R (c i), fun i j hij => ?_, fun i => ⟨h.subvariety_img (hsub i).1,
    img_mono (hsub i).2⟩⟩
  have hlt : c i < c j := hc hij
  refine lt_of_le_of_ne (img_mono hlt.le) fun heq => hlt.ne ?_
  rw [← h.img_reverse_img (hsub i).1.1, ← h.img_reverse_img (hsub j).1.1]
  exact congrArg (img (flip R)) heq

end SiegelZilberPink.F

theorem SiegelZilberPink.F.closed_transport_along_correspondence : SiegelZilberPink.F.ZeroSetTransport := by
  intro A X 𝓕 R h
  refine ⟨h.reverse, fun W hW => ⟨h.closed_img hW, fun τ τ' hR => ⟨fun hτ => ⟨τ, hτ, hR⟩,
    h.mem_of_mem_img hW hR⟩, h.img_reverse_img hW, h.subvariety_img, ?_⟩⟩
  refine le_antisymm ?_ (h.chains_subset_chains_img W)
  have := h.reverse.chains_subset_chains_img (img R W)
  rwa [h.img_reverse_img hW] at this
