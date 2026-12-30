import Mathlib
import ZilberPink.Siegel.SizeStatements
import ZilberPink.Siegel.WeaklySpecial.SymplecticAction
import ZilberPink.Siegel.WeaklySpecial.DomainsThroughPoint
import ZilberPink.Siegel.WeaklySpecial.RationalTransport
import ZilberPink.Siegel.WeaklySpecial.TranslationsAndCompacts
import ZilberPink.Siegel.WeaklySpecial.SiegelSetFiniteness

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem act_mem_siegel (hL2 : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act γ.1 τ ∈ siegel g := by
  obtain ⟨h₁, h₂, -, h₄⟩ := hL2 g
  rw [h₁]
  exact ((h₄ _ (h₂ γ).1).2 τ hτ).1

private theorem act_mul_apply (hL2 : L2) (δ γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (δ * γ).1 τ = act δ.1 (act γ.1 τ) := by
  obtain ⟨h₁, h₂, -, h₄⟩ := hL2 g
  have hmul : toQ (δ * γ).1 = toQ δ.1 * toQ γ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h₁, h₁, h₁, hmul]
  exact ((h₄ _ (h₂ γ).1).2 τ hτ).2.2 _ (h₂ δ).1

private theorem act_inv_act (hL2 : L2) (δ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act δ⁻¹.1 (act δ.1 τ) = τ := by
  obtain ⟨h₁, -, h₃, -⟩ := hL2 g
  rw [← act_mul_apply hL2 _ _ hτ, inv_mul_cancel, h₁]
  have hone : toQ (1 : Sp g).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hone]
  exact (h₃ τ).1

private theorem image_weaklySpecial_eq (hL2 : L2) (lieTransportOfStructure₃ : LieTransportOfStructure) {𝔩 : Lie g} {τ₀ : Pt g} (hN : Nor 𝔩 τ₀)
    (γ : Sp g) : ∃ 𝔩' : Lie g, Nor 𝔩' (act γ.1 τ₀) ∧ act γ.1 '' ws 𝔩 τ₀ = ws 𝔩' (act γ.1 τ₀) := by
  obtain ⟨h₁, h₂, -, -⟩ := hL2 g
  have hα := (h₂ γ).1
  obtain ⟨𝔩', hC⟩ := (lieTransportOfStructure₃ g _ hα).1 𝔩
  have h := ((lieTransportOfStructure₃ g _ hα).2.2 𝔩 𝔩' hC).2.2 τ₀ hN.1
  have hact : act γ.1 = rationalSiegelAction (toQ γ.1) := funext (h₁ γ.1)
  exact ⟨𝔩', hact ▸ h.1 hN, hact ▸ h.2.2.2.1⟩

private theorem meets_finite (hL2 : L2) (hS7 : S7) (hW : FiniteTranslatesMeetReduced) {𝔩 : Lie g} {τ₀ : Pt g}
    (hN : Nor 𝔩 τ₀) (K : Set (Pt g)) (hK : K ⊆ siegel g) (hKc : IsCompact K) :
    (meets (ws 𝔩 τ₀) K).Finite := by
  obtain ⟨c, G, hc, hG⟩ := (hS7 g).2.2.2.1 K hK hKc
  have hF := hW g c 𝔩 τ₀ hc hN
  refine (G.finite_toSet.biUnion fun δ _ => hF.image fun Z => act δ⁻¹.1 '' Z).subset ?_
  rintro Z ⟨⟨γ, rfl⟩, κ, hκZ, hκK⟩
  obtain ⟨δ, hδG, hδ⟩ := hG κ hκK
  have hcomp : act δ.1 '' (act γ.1 '' ws 𝔩 τ₀) = act (δ * γ).1 '' ws 𝔩 τ₀ := by
    rw [Set.image_image]
    exact Set.image_congr fun τ hτ => (act_mul_apply hL2 δ γ hτ.1).symm
  have hred : act δ.1 '' (act γ.1 '' ws 𝔩 τ₀) ∈ meets (ws 𝔩 τ₀) {τ | Reduced c τ} :=
    ⟨⟨δ * γ, hcomp⟩, act δ.1 κ, Set.mem_image_of_mem _ hκZ, hδ⟩
  have hback : act δ⁻¹.1 '' (act δ.1 '' (act γ.1 '' ws 𝔩 τ₀)) = act γ.1 '' ws 𝔩 τ₀ := by
    rw [Set.image_image]
    conv_rhs => rw [← Set.image_id (act γ.1 '' ws 𝔩 τ₀)]
    refine Set.image_congr ?_
    rintro σ ⟨τ, hτ, rfl⟩
    exact act_inv_act hL2 δ (act_mem_siegel hL2 γ hτ.1)
  exact Set.mem_biUnion (Finset.mem_coe.2 hδG) ⟨_, hred, hback⟩

theorem translatesLocallyFinite_holds : TranslatesLocallyFinite := by
  have hL2 := L2_holds
  have hL9 := L9_holds
  have lieTransportOfStructure₃ := lieTransportOfStructure_holds
  have hS7 := siegel_translations_and_compact_sets
  have hW := finiteTranslatesMeetSiegelSet_holds
  intro g 𝔩 τ₀ hN
  refine ⟨meets_finite hL2 hS7 hW hN, fun Γ => ?_⟩
  have hfam : ∀ (O K : Set (Pt g)), IsCompact K → K ⊆ siegel g → O ∩ siegel g ⊆ K →
      ∃ 𝒳 : Set (Set (Pt g)), 𝒳.Finite ∧ (∀ Z ∈ 𝒳, ∃ γ ∈ Γ, Z = act γ.1 '' ws 𝔩 τ₀) ∧
        O ∩ orb Γ (ws 𝔩 τ₀) ⊆ ⋃₀ 𝒳 := by
    intro O K hKc hKs hOK
    refine ⟨{Z ∈ meets (ws 𝔩 τ₀) K | ∃ γ ∈ Γ, Z = act γ.1 '' ws 𝔩 τ₀},
      (meets_finite hL2 hS7 hW hN K hKs hKc).subset fun Z hZ => hZ.1, fun Z hZ => hZ.2, ?_⟩
    rintro σ ⟨hσO, γ, hγ, τ, hτ, rfl⟩
    have hs : act γ.1 τ ∈ siegel g := act_mem_siegel hL2 γ hτ.1
    exact ⟨act γ.1 '' ws 𝔩 τ₀, ⟨⟨⟨γ, rfl⟩, act γ.1 τ, Set.mem_image_of_mem _ hτ, hOK ⟨hσO, hs⟩⟩,
      γ, hγ, rfl⟩, Set.mem_image_of_mem _ hτ⟩
  refine ⟨fun τ hτ hcl => ?_, fun 𝔩' τ' hN' hsub => ?_⟩
  · obtain ⟨O, K, hO, hτO, hKc, hKs, hOK⟩ := (hS7 g).2.2.2.2 τ hτ
    obtain ⟨𝒳, h𝒳, hZ, hcov⟩ := hfam O K hKc hKs hOK
    have hcl' : τ ∈ closure (⋃₀ 𝒳) := closure_mono hcov (hO.inter_closure ⟨hτO, hcl⟩)
    rw [h𝒳.closure_sUnion, Set.mem_iUnion₂] at hcl'
    obtain ⟨Z, hZ𝒳, hτZ⟩ := hcl'
    obtain ⟨γ, hγ, rfl⟩ := hZ Z hZ𝒳
    obtain ⟨𝔩'', hN'', heq⟩ := image_weaklySpecial_eq hL2 lieTransportOfStructure₃ hN γ
    rw [heq] at hτZ
    have hmem := (hL9 g 𝔩'' _ hN'').2.2.1 τ hτ hτZ
    rw [← heq] at hmem
    obtain ⟨τ'', hτ'', rfl⟩ := hmem
    exact ⟨γ, hγ, τ'', hτ'', rfl⟩
  · obtain ⟨O, K, hO, hτO, hKc, hKs, hOK⟩ := (hS7 g).2.2.2.2 τ' hN'.1
    obtain ⟨𝒳, h𝒳, hZ, hcov⟩ := hfam O K hKc hKs hOK
    have hws : ∀ Z ∈ 𝒳, ∃ 𝔩'' τ'', Nor 𝔩'' τ'' ∧ Z = ws 𝔩'' τ'' := by
      intro Z hZ𝒳
      obtain ⟨γ, -, rfl⟩ := hZ Z hZ𝒳
      obtain ⟨𝔩'', hN'', heq⟩ := image_weaklySpecial_eq hL2 lieTransportOfStructure₃ hN γ
      exact ⟨𝔩'', _, hN'', heq⟩
    obtain ⟨Z, hZ𝒳, hsubZ⟩ := (hL9 g 𝔩' τ' hN').2.2.2.2 O 𝒳 hO hτO h𝒳 hws
      fun σ hσ => hcov ⟨hσ.1, hsub hσ.2⟩
    obtain ⟨γ, hγ, rfl⟩ := hZ Z hZ𝒳
    exact ⟨γ, hγ, hsubZ⟩

end SiegelZilberPink
