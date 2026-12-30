import Mathlib
import ZilberPink.Siegel.SizeStatements
import ZilberPink.Siegel.WeaklySpecial.SymplecticAction
import ZilberPink.Siegel.WeaklySpecial.DomainsThroughPoint
import ZilberPink.Siegel.WeaklySpecial.RationalTransport
import ZilberPink.Siegel.WeaklySpecial.TranslationsAndCompacts
import ZilberPink.Siegel.WeaklySpecial.LocalFiniteness

set_option autoImplicit false
namespace SiegelZilberPink

variable {g : ℕ}

private lemma toQ_mul (a b : Mat g ℤ) : toQ (a * b) = toQ a * toQ b :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma toQ_one : toQ (1 : Mat g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma act_mul (hL2 : L2) (γ δ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act γ.1 (act δ.1 τ) = act (γ * δ).1 τ := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  simp only [h1]
  rw [show ((γ * δ : Sp g) : Mat g ℤ) = γ.1 * δ.1 from rfl, toQ_mul]
  exact (((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1).symm

private lemma act_one_left (hL2 : L2) (τ : Pt g) : act (1 : Sp g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  rw [h1, show ((1 : Sp g) : Mat g ℤ) = 1 from rfl, toQ_one]
  exact (h3 τ).1

private lemma act_inv_act (hL2 : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (γ⁻¹).1 (act γ.1 τ) = τ := by
  rw [act_mul hL2 _ _ hτ, inv_mul_cancel, act_one_left hL2]

private lemma act_act_inv (hL2 : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act γ.1 (act (γ⁻¹).1 τ) = τ := by
  rw [act_mul hL2 _ _ hτ, mul_inv_cancel, act_one_left hL2]

theorem pointsOffTranslates_holds : SingleTranslateOpenDense := by
  intro g 𝔩 τ₀ O hN hO ⟨τ₁, hτ₁O, hτ₁X⟩
  have hL2 := L2_holds
  obtain ⟨hτ₀X, hrebase, -, hsub, -⟩ := L9_holds g 𝔩 τ₀ hN
  have htrans : ∀ γ : Sp g, ∃ 𝔩' τ', Nor 𝔩' τ' ∧ act γ.1 '' ws 𝔩 τ₀ = ws 𝔩' τ' ∧
      md 𝔩' τ' = md 𝔩 τ₀ := by
    intro γ
    obtain ⟨h1, h2, -, -⟩ := hL2 g
    obtain ⟨hcj, -, hcon⟩ := lieTransportOfStructure_holds g _ (h2 γ).1
    obtain ⟨𝔩', h𝔩'⟩ := hcj 𝔩
    obtain ⟨-, -, hrest⟩ := hcon 𝔩 𝔩' h𝔩'
    obtain ⟨hnor, -, -, himg, hmd⟩ := hrest τ₀ hN.1
    refine ⟨𝔩', _, hnor hN, ?_, hmd⟩
    rw [← himg]
    exact Set.image_congr fun τ _ => h1 _ _
  have hnocontain : ∀ γ : Sp g, ws 𝔩 τ₀ ⊆ act γ.1 '' ws 𝔩 τ₀ → act γ.1 '' ws 𝔩 τ₀ = ws 𝔩 τ₀ := by
    intro γ hXZ
    obtain ⟨𝔩', τ', hN', hZ, hmd⟩ := htrans γ
    rw [hZ] at hXZ ⊢
    obtain ⟨-, hreb', -, -, -⟩ := L9_holds g 𝔩' τ' hN'
    obtain ⟨hN'₀, hws', hmd'⟩ := hreb' τ₀ (hXZ hτ₀X)
    rw [← hws'] at hXZ ⊢
    exact (((hsub 𝔩' hN'₀).2 hXZ).2 (by rw [hmd', hmd])).symm
  obtain ⟨O₁, K, hO₁, hτ₁O₁, hK, hKs, hO₁K⟩ := (siegel_translations_and_compact_sets g).2.2.2.2 τ₁ hτ₁X.1
  have hfin : (meets (ws 𝔩 τ₀) K).Finite := (translatesLocallyFinite_holds g 𝔩 τ₀ hN).1 K hKs hK
  set 𝒳 : Set (Set (Pt g)) := {Z ∈ meets (ws 𝔩 τ₀) K | Z ≠ ws 𝔩 τ₀}
  have h𝒳fin : 𝒳.Finite := hfin.subset fun Z hZ => hZ.1
  have h𝒳ws : ∀ Z ∈ 𝒳, ∃ 𝔩' τ', Nor 𝔩' τ' ∧ Z = ws 𝔩' τ' := by
    rintro Z ⟨⟨⟨γ, rfl⟩, -⟩, -⟩
    obtain ⟨𝔩', τ', hN', hZ, -⟩ := htrans γ
    exact ⟨𝔩', τ', hN', hZ⟩
  obtain ⟨hN₁, hws₁, -⟩ := hrebase τ₁ hτ₁X
  have hτ₂ : ∃ τ₂ ∈ O ∩ O₁ ∩ ws 𝔩 τ₀, τ₂ ∉ ⋃₀ 𝒳 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨-, -, -, -, hcov⟩ := L9_holds g 𝔩 τ₁ hN₁
    obtain ⟨Z, hZ𝒳, hXZ⟩ := hcov (O ∩ O₁) 𝒳 (hO.inter hO₁) ⟨hτ₁O, hτ₁O₁⟩ h𝒳fin h𝒳ws
      (by rw [hws₁]; exact hcon)
    rw [hws₁] at hXZ
    obtain ⟨⟨⟨γ, rfl⟩, -⟩, hne⟩ := hZ𝒳
    exact hne (hnocontain γ hXZ)
  obtain ⟨τ₂, ⟨⟨hτ₂O, hτ₂O₁⟩, hτ₂X⟩, hτ₂n⟩ := hτ₂
  have hclosed : ∀ τ ∈ siegel g, τ ∈ closure (⋃₀ 𝒳) → τ ∈ ⋃₀ 𝒳 := by
    intro τ hτs hτc
    rw [h𝒳fin.closure_sUnion, Set.mem_iUnion₂] at hτc
    obtain ⟨Z, hZ, hτZ⟩ := hτc
    obtain ⟨𝔩', τ', hN', rfl⟩ := h𝒳ws Z hZ
    exact ⟨_, hZ, (L9_holds g 𝔩' τ' hN').2.2.1 τ hτs hτZ⟩
  refine ⟨O ∩ O₁ ∩ (closure (⋃₀ 𝒳))ᶜ, fun τ h => h.1.1,
    (hO.inter hO₁).inter isClosed_closure.isOpen_compl,
    ⟨τ₂, ⟨⟨hτ₂O, hτ₂O₁⟩, fun hc => hτ₂n (hclosed τ₂ hτ₂X.1 hc)⟩, hτ₂X⟩, ?_⟩
  rintro τ ⟨⟨⟨-, hτO₁⟩, hτc⟩, hτX⟩ γ hγτ
  have hτs : τ ∈ siegel g := hτX.1
  have hinv : act (γ⁻¹).1 '' ws 𝔩 τ₀ = ws 𝔩 τ₀ := by
    by_contra hne
    have hτZ : τ ∈ act (γ⁻¹).1 '' ws 𝔩 τ₀ := ⟨_, hγτ, act_inv_act hL2 γ hτs⟩
    exact hτc (subset_closure ⟨_, ⟨⟨⟨γ⁻¹, rfl⟩, τ, hτZ, hO₁K ⟨hτO₁, hτs⟩⟩, hne⟩, hτZ⟩)
  calc act γ.1 '' ws 𝔩 τ₀ = act γ.1 '' (act (γ⁻¹).1 '' ws 𝔩 τ₀) := by rw [hinv]
    _ = ws 𝔩 τ₀ := by
      rw [Set.image_image]
      exact (Set.image_congr fun x hx => act_act_inv hL2 γ hx.1).trans (Set.image_id _)

end SiegelZilberPink
