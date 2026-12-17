/- Reading edition
Shows a relation matching vanishing of functions both ways transports closed sets,
irreducibility and chains, with the reverse relation undoing the image, so dimension data
transfer along correspondences.
-/

import Mathlib
import P.Siegel.A.AbstractAtypicalIntersectionFramework
set_option autoImplicit false

namespace Siegel2.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {R : A → A → Prop}

private theorem Closed2.subset_ambient {W : Set A} (hW : Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private theorem relImage_mono {W W' : Set A} (h : W ⊆ W') : relImage R W ⊆ relImage R W' := by
  rintro τ' ⟨τ, hτ, hR⟩
  exact ⟨τ, h hτ, hR⟩

private theorem IsZeroLocusCorrespondence.symm10 (h : IsZeroLocusCorrespondence X 𝓕 R) : IsZeroLocusCorrespondence X 𝓕 (flip R) where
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

private theorem IsZeroLocusCorrespondence.mem_of_related_mem_relImage (h : IsZeroLocusCorrespondence X 𝓕 R) {W : Set A} (hW : Closed2 X 𝓕 W) {τ τ' : A}
    (hR : R τ τ') (hτ' : τ' ∈ relImage R W) : τ ∈ W := by
  obtain ⟨T, hT, rfl⟩ := hW
  obtain ⟨σ, hσ, hSigma⟩ := hτ'
  refine ⟨(h.mem τ τ' hR).1, fun f hf => ?_⟩
  obtain ⟨f', -, hiff⟩ := h.fwd f (hT hf)
  exact (hiff τ τ' hR).2 ((hiff σ τ' hSigma).1 (hσ.2 f hf))

private theorem IsZeroLocusCorrespondence.closed_relImage (h : IsZeroLocusCorrespondence X 𝓕 R) {W : Set A} (hW : Closed2 X 𝓕 W) :
    Closed2 X 𝓕 (relImage R W) := by
  obtain ⟨T, hT, rfl⟩ := hW
  refine ⟨{f' | f' ∈ 𝓕 ∧ ∃ f ∈ T, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)}, fun f' hf' => hf'.1, ?_⟩
  ext τ'
  constructor
  · rintro ⟨τ, hτ, hR⟩
    refine ⟨(h.mem τ τ' hR).2, ?_⟩
    rintro f' ⟨-, f, hf, hiff⟩
    exact (hiff τ τ' hR).1 (hτ.2 f hf)
  · rintro ⟨hτ', hTauSpec⟩
    obtain ⟨τ, hR⟩ := h.right τ' hτ'
    refine ⟨τ, ⟨(h.mem τ τ' hR).1, fun f hf => ?_⟩, hR⟩
    obtain ⟨f', hf', hiff⟩ := h.fwd f (hT hf)
    exact (hiff τ τ' hR).2 (hTauSpec f' ⟨hf', f, hf, hiff⟩)

private theorem IsZeroLocusCorrespondence.relImage_flip_relImage (h : IsZeroLocusCorrespondence X 𝓕 R) {W : Set A} (hW : Closed2 X 𝓕 W) :
    relImage (flip R) (relImage R W) = W := by
  ext τ
  constructor
  · rintro ⟨τ', hτ', hR⟩
    exact h.mem_of_related_mem_relImage hW hR hτ'
  · intro hτ
    obtain ⟨τ', hR⟩ := h.left τ (hW.subset_ambient hτ)
    exact ⟨τ', ⟨τ, hτ, hR⟩, hR⟩

private theorem IsZeroLocusCorrespondence.irreducible_relImage (h : IsZeroLocusCorrespondence X 𝓕 R) {W : Set A} (hW : Subvariety2 X 𝓕 W) :
    Subvariety2 X 𝓕 (relImage R W) := by
  obtain ⟨hWFirst, ⟨τ, hτ⟩, hirr⟩ := hW
  refine ⟨h.closed_relImage hWFirst, ?_, fun Y Z hY fibreInterpInt hLast => ?_⟩
  · obtain ⟨τ', hR⟩ := h.left τ (hWFirst.subset_ambient hτ)
    exact ⟨τ', τ, hτ, hR⟩
  have hr := h.symm10
  have hcover : W ⊆ relImage (flip R) Y ∪ relImage (flip R) Z := by
    intro σ hσ
    obtain ⟨σ', hR⟩ := h.left σ (hWFirst.subset_ambient hσ)
    rcases hLast ⟨σ, hσ, hR⟩ with hY' | hZ'
    · exact Or.inl ⟨σ', hY', hR⟩
    · exact Or.inr ⟨σ', hZ', hR⟩
  rcases hirr _ _ (hr.closed_relImage hY) (hr.closed_relImage fibreInterpInt) hcover with hW' | hW'
  · left
    exact (relImage_mono hW').trans (hr.relImage_flip_relImage hY).subset
  · right
    exact (relImage_mono hW').trans (hr.relImage_flip_relImage fibreInterpInt).subset

private theorem IsZeroLocusCorrespondence.chains_subset_relImage (h : IsZeroLocusCorrespondence X 𝓕 R) (W : Set A) :
    chains2 X 𝓕 W ⊆ chains2 X 𝓕 (relImage R W) := by
  rintro n ⟨c, hc, hsub⟩
  refine ⟨fun i => relImage R (c i), fun i j hij => ?_, fun i => ⟨h.irreducible_relImage (hsub i).1,
    relImage_mono (hsub i).2⟩⟩
  have hlt : c i < c j := hc hij
  refine lt_of_le_of_ne (relImage_mono hlt.le) fun heq => hlt.ne ?_
  rw [← h.relImage_flip_relImage (hsub i).1.1, ← h.relImage_flip_relImage (hsub j).1.1]
  exact congrArg (relImage (flip R)) heq

end Siegel2.F

theorem Siegel2.F.correspondence_transfer : Siegel2.F.HasPairedFlagTransfer := by
  intro A X 𝓕 R h
  refine ⟨h.symm10, fun W hW => ⟨h.closed_relImage hW, fun τ τ' hR => ⟨fun hτ => ⟨τ, hτ, hR⟩,
    h.mem_of_related_mem_relImage hW hR⟩, h.relImage_flip_relImage hW, h.irreducible_relImage, ?_⟩⟩
  refine le_antisymm ?_ (h.chains_subset_relImage W)
  have := h.symm10.chains_subset_relImage (relImage R W)
  rwa [h.relImage_flip_relImage hW] at this
