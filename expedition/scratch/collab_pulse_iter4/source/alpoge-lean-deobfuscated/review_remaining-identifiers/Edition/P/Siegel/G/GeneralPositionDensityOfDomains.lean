/- Reading edition
Proves that near any point of a Lie domain there is an open set where every integral
symplectic element mapping a point back into the domain stabilizes the whole domain.
-/

import Mathlib
import P.Siegel.R.ReducedSiegelGeometryAndProjectionBounds
import P.Siegel.R.RationalSymplecticActionOnSiegelSpace
import P.Siegel.L.LocalStructureOfWeaklySpecialLoci
import P.Siegel.L.LieDomainTransportBySymplecticConjugation
import P.Siegel.S.SiegelTranslationsAndCompactReduction
import P.Siegel.T.TranslateFinitenessForWeakLoci

set_option autoImplicit false
namespace Siegel2

variable {g : ℕ}

private lemma intToRat_mul2 (a b : MatrixFamily g ℤ) : intToRat (a * b) = intToRat a * intToRat b :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma intToRat_one : intToRat (1 : MatrixFamily g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma arithmeticAction_comp (hL2 : GramDeterminantBounds) (γ δ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 γ.1 (act2 δ.1 τ) = act2 (γ * δ).1 τ := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  simp only [h1]
  rw [show ((γ * δ : SubFamily g) : MatrixFamily g ℤ) = γ.1 * δ.1 from rfl, intToRat_mul2]
  exact (((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1).symm

private lemma arithmeticAction_one_apply2 (hL2 : GramDeterminantBounds) (τ : CoordinateFamily g) : act2 (1 : SubFamily g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  rw [h1, show ((1 : SubFamily g) : MatrixFamily g ℤ) = 1 from rfl, intToRat_one]
  exact (h3 τ).1

private lemma arithmeticAction_inv_action2 (hL2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (γ⁻¹).1 (act2 γ.1 τ) = τ := by
  rw [arithmeticAction_comp hL2 _ _ hτ, inv_mul_cancel, arithmeticAction_one_apply2 hL2]

private lemma arithmeticAction_action_inv2 (hL2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 γ.1 (act2 (γ⁻¹).1 τ) = τ := by
  rw [arithmeticAction_comp hL2 _ _ hτ, mul_inv_cancel, arithmeticAction_one_apply2 hL2]

theorem general_position_density2 : GeneralPositionDensity := by
  intro g 𝔩 τ₀ O hN hO ⟨τ₁, hMemO7, hTauOne2⟩
  have hL2 := gram_bounds
  obtain ⟨hOpen, hPointDescription, -, hsub, -⟩ := locus_structure_properties g 𝔩 τ₀ hN
  have hConj : ∀ γ : SubFamily g, ∃ liePrime τ', TorsionMatrixCompatibility liePrime τ' ∧ act2 γ.1 '' lieLocus 𝔩 τ₀ = lieLocus liePrime τ' ∧
      hFinMod liePrime τ' = hFinMod 𝔩 τ₀ := by
    intro γ
    obtain ⟨h1, h2, -, -⟩ := hL2 g
    obtain ⟨hcj, -, hcon⟩ := lie_domain_transport g _ (h2 γ).1
    obtain ⟨liePrime, hLiePrime⟩ := hcj 𝔩
    obtain ⟨-, -, hRest⟩ := hcon 𝔩 liePrime hLiePrime
    obtain ⟨hOpenSet, -, -, hSubset, hPeriodLe3⟩ := hRest τ₀ hN.1
    refine ⟨liePrime, _, hOpenSet hN, ?_, hPeriodLe3⟩
    rw [← hSubset]
    exact Set.image_congr fun τ _ => h1 _ _
  have hImageEqOfSubset : ∀ γ : SubFamily g, lieLocus 𝔩 τ₀ ⊆ act2 γ.1 '' lieLocus 𝔩 τ₀ → act2 γ.1 '' lieLocus 𝔩 τ₀ = lieLocus 𝔩 τ₀ := by
    intro γ hXZ
    obtain ⟨liePrime, τ', hN', hDataZ, hPeriodLe3⟩ := hConj γ
    rw [hDataZ] at hXZ ⊢
    obtain ⟨-, hPointDescriptionPrime, -, -, -⟩ := locus_structure_properties g liePrime τ' hN'
    obtain ⟨hTauMember, hMem, hLast⟩ := hPointDescriptionPrime τ₀ (hXZ hOpen)
    rw [← hMem] at hXZ ⊢
    exact (((hsub liePrime hTauMember).2 hXZ).2 (by rw [hLast, hPeriodLe3])).symm
  obtain ⟨O₁, K, hOpenO, hMemOpen2, hK, hKs, hLocalCover2⟩ := (siegel_translation_and_compactness g).2.2.2.2 τ₁ hTauOne2.1
  have hfin : (translatesMeeting (lieLocus 𝔩 τ₀) K).Finite := (local_finiteness_and_translate_lifting2 g 𝔩 τ₀ hN).1 K hKs hK
  set 𝒳 : Set (Set (CoordinateFamily g)) := {Z ∈ translatesMeeting (lieLocus 𝔩 τ₀) K | Z ≠ lieLocus 𝔩 τ₀}
  have hFamilyFinite : 𝒳.Finite := hfin.subset fun Z hDataZ => hDataZ.1
  have hFamilyRepr : ∀ Z ∈ 𝒳, ∃ liePrime τ', TorsionMatrixCompatibility liePrime τ' ∧ Z = lieLocus liePrime τ' := by
    rintro Z ⟨⟨⟨γ, rfl⟩, -⟩, -⟩
    obtain ⟨liePrime, τ', hN', hDataZ, -⟩ := hConj γ
    exact ⟨liePrime, τ', hN', hDataZ⟩
  obtain ⟨hN₁, hSub, -⟩ := hPointDescription τ₁ hTauOne2
  have hτ₂ : ∃ τ₂ ∈ O ∩ O₁ ∩ lieLocus 𝔩 τ₀, τ₂ ∉ ⋃₀ 𝒳 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨-, -, -, -, hcov⟩ := locus_structure_properties g 𝔩 τ₁ hN₁
    obtain ⟨Z, hZMem, hXZ⟩ := hcov (O ∩ O₁) 𝒳 (hO.inter hOpenO) ⟨hMemO7, hMemOpen2⟩ hFamilyFinite hFamilyRepr
      (by rw [hSub]; exact hcon)
    rw [hSub] at hXZ
    obtain ⟨⟨⟨γ, rfl⟩, -⟩, hNotMem⟩ := hZMem
    exact hNotMem (hImageEqOfSubset γ hXZ)
  obtain ⟨τ₂, ⟨⟨hTauMemO, hTauMemOpen⟩, hTauCompatible⟩, hOutsideClosed⟩ := hτ₂
  have hclosed : ∀ τ ∈ siegelProof g, τ ∈ closure (⋃₀ 𝒳) → τ ∈ ⋃₀ 𝒳 := by
    intro τ hSiegel6 hNotClosure
    rw [hFamilyFinite.closure_sUnion, Set.mem_iUnion₂] at hNotClosure
    obtain ⟨Z, hDataZ, hImage4⟩ := hNotClosure
    obtain ⟨liePrime, τ', hN', rfl⟩ := hFamilyRepr Z hDataZ
    exact ⟨_, hDataZ, (locus_structure_properties g liePrime τ' hN').2.2.1 τ hSiegel6 hImage4⟩
  refine ⟨O ∩ O₁ ∩ (closure (⋃₀ 𝒳))ᶜ, fun τ h => h.1.1,
    (hO.inter hOpenO).inter isClosed_closure.isOpen_compl,
    ⟨τ₂, ⟨⟨hTauMemO, hTauMemOpen⟩, fun hc => hOutsideClosed (hclosed τ₂ hTauCompatible.1 hc)⟩, hTauCompatible⟩, ?_⟩
  rintro τ ⟨⟨⟨-, hMemNeighborhood⟩, hNotClosure⟩, hNotMem2⟩ γ hGammaMem
  have hSiegel6 : τ ∈ siegelProof g := hNotMem2.1
  have hinv : act2 (γ⁻¹).1 '' lieLocus 𝔩 τ₀ = lieLocus 𝔩 τ₀ := by
    by_contra hNotMem
    have hImage4 : τ ∈ act2 (γ⁻¹).1 '' lieLocus 𝔩 τ₀ := ⟨_, hGammaMem, arithmeticAction_inv_action2 hL2 γ hSiegel6⟩
    exact hNotClosure (subset_closure ⟨_, ⟨⟨⟨γ⁻¹, rfl⟩, τ, hImage4, hLocalCover2 ⟨hMemNeighborhood, hSiegel6⟩⟩, hNotMem⟩, hImage4⟩)
  calc act2 γ.1 '' lieLocus 𝔩 τ₀ = act2 γ.1 '' (act2 (γ⁻¹).1 '' lieLocus 𝔩 τ₀) := by rw [hinv]
    _ = lieLocus 𝔩 τ₀ := by
      rw [Set.image_image]
      exact (Set.image_congr fun x hx => arithmeticAction_action_inv2 hL2 γ hx.1).trans                           (Set.image_id _)

end Siegel2
