/- Reading edition
Shows the integral symplectic action composes correctly and transports compatible loci to
compatible loci, then combines this with a reduction-set finiteness input to prove only
finitely many translates meet any compact set.
-/

import Mathlib
import P.Siegel.R.ReducedSiegelGeometryAndProjectionBounds
import P.Siegel.R.RationalSymplecticActionOnSiegelSpace
import P.Siegel.L.LocalStructureOfWeaklySpecialLoci
import P.Siegel.L.LieDomainTransportBySymplecticConjugation
import P.Siegel.S.SiegelTranslationsAndCompactReduction
import P.Siegel.F.FiniteTranslatesMeetingReducedSet

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem arithmeticAction_mem_siegel4 (hL2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 γ.1 τ ∈ siegelProof g := by
  obtain ⟨h₁, h₂, -, h₄⟩ := hL2 g
  rw [h₁]
  exact ((h₄ _ (h₂ γ).1).2 τ hτ).1

private theorem arithmetic_action_mul5 (hL2 : GramDeterminantBounds) (δ γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (δ * γ).1 τ = act2 δ.1 (act2 γ.1 τ) := by
  obtain ⟨h₁, h₂, -, h₄⟩ := hL2 g
  have hmul : intToRat (δ * γ).1 = intToRat δ.1 * intToRat γ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h₁, h₁, h₁, hmul]
  exact ((h₄ _ (h₂ γ).1).2 τ hτ).2.2 _ (h₂ δ).1

private theorem arithmeticAction_inv_action3 (hL2 : GramDeterminantBounds) (δ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 δ⁻¹.1 (act2 δ.1 τ) = τ := by
  obtain ⟨h₁, -, h₃, -⟩ := hL2 g
  rw [← arithmetic_action_mul5 hL2 _ _ hτ, inv_mul_cancel, h₁]
  have hOne : intToRat (1 : SubFamily g).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hOne]
  exact (h₃ τ).1

private theorem exists_lie_image_of_action (hL2 : GramDeterminantBounds) (lieTransport : LieDomainTransportByIsomorphism) {𝔩 : Lie g} {τ₀ : CoordinateFamily g} (hN : TorsionMatrixCompatibility 𝔩 τ₀)
    (γ : SubFamily g) : ∃ liePrime : Lie g, TorsionMatrixCompatibility liePrime (act2 γ.1 τ₀) ∧ act2 γ.1 '' lieLocus 𝔩 τ₀ = lieLocus liePrime (act2 γ.1 τ₀) := by
  obtain ⟨h₁, h₂, -, -⟩ := hL2 g
  have hα := (h₂ γ).1
  obtain ⟨liePrime, hC⟩ := (lieTransport g _ hα).1 𝔩
  have h := ((lieTransport g _ hα).2.2 𝔩 liePrime hC).2.2 τ₀ hN.1
  have hact : act2 γ.1 = rationalSymplecticAction (intToRat γ.1) := funext (h₁ γ.1)
  exact ⟨liePrime, hact ▸ h.1 hN, hact ▸ h.2.2.2.1⟩

private theorem finite_translates_meeting_compact (hL2 : GramDeterminantBounds) (hLocalCharts : ReductionTheoryFacts) (hW : FiniteTranslatesMeetingReducedSet) {𝔩 : Lie g} {τ₀ : CoordinateFamily g}
    (hN : TorsionMatrixCompatibility 𝔩 τ₀) (K : Set (CoordinateFamily g)) (hK : K ⊆ siegelProof g) (hKc : IsCompact K) :
    (translatesMeeting (lieLocus 𝔩 τ₀) K).Finite := by
  obtain ⟨c, G, hc, hG⟩ := (hLocalCharts g).2.2.2.1 K hK hKc
  have hF := hW g c 𝔩 τ₀ hc hN
  refine (G.finite_toSet.biUnion fun δ _ => hF.image fun Z => act2 δ⁻¹.1 '' Z).subset ?_
  rintro Z ⟨⟨γ, rfl⟩, κ, hKappaMem2, hKappa⟩
  obtain ⟨δ, hDeltaMem, hδ⟩ := hG κ hKappa
  have hcomp : act2 δ.1 '' (act2 γ.1 '' lieLocus 𝔩 τ₀) = act2 (δ * γ).1 '' lieLocus 𝔩 τ₀ := by
    rw [Set.image_image]
    exact Set.image_congr fun τ hτ => (arithmetic_action_mul5 hL2 δ γ hτ.1).symm
  have hImage : act2 δ.1 '' (act2 γ.1 '' lieLocus 𝔩 τ₀) ∈ translatesMeeting (lieLocus 𝔩 τ₀) {τ | IsReduced3 c τ} :=
    ⟨⟨δ * γ, hcomp⟩, act2 δ.1 κ, Set.mem_image_of_mem _ hKappaMem2, hδ⟩
  have hInvImage : act2 δ⁻¹.1 '' (act2 δ.1 '' (act2 γ.1 '' lieLocus 𝔩 τ₀)) = act2 γ.1 '' lieLocus 𝔩 τ₀ := by
    rw [Set.image_image]
    conv_rhs => rw [← Set.image_id (act2 γ.1 '' lieLocus 𝔩 τ₀)]
    refine Set.image_congr ?_
    rintro σ ⟨τ, hτ, rfl⟩
    exact arithmeticAction_inv_action3 hL2 δ (arithmeticAction_mem_siegel4 hL2 γ hτ.1)
  exact Set.mem_biUnion (Finset.mem_coe.2 hDeltaMem) ⟨_, hImage, hInvImage⟩

theorem local_finiteness_and_translate_lifting2 : LocalFinitenessAndTranslateLifting := by
  have hL2 := gram_bounds
  have hAux := locus_structure_properties
  have lieTransport := lie_domain_transport
  have hLocalCharts := siegel_translation_and_compactness
  have hW := finite_translates_meeting_reduced_set2
  intro g 𝔩 τ₀ hN
  refine ⟨finite_translates_meeting_compact hL2 hLocalCharts hW hN, fun Γ => ?_⟩
  have hCompact : ∀ (O K : Set (CoordinateFamily g)), IsCompact K → K ⊆ siegelProof g → O ∩ siegelProof g ⊆ K →
      ∃ 𝒳 : Set (Set (CoordinateFamily g)), 𝒳.Finite ∧ (∀ Z ∈ 𝒳, ∃ γ ∈ Γ, Z = act2 γ.1 '' lieLocus 𝔩 τ₀) ∧
        O ∩ orbitSet Γ (lieLocus 𝔩 τ₀) ⊆ ⋃₀ 𝒳 := by
    intro O K hKc hKs hNbhdSpec
    refine ⟨{Z ∈ translatesMeeting (lieLocus 𝔩 τ₀) K | ∃ γ ∈ Γ, Z = act2 γ.1 '' lieLocus 𝔩 τ₀},
      (finite_translates_meeting_compact hL2 hLocalCharts hW hN K hKs hKc).subset fun Z hDataZ => hDataZ.1, fun Z hDataZ => hDataZ.2, ?_⟩
    rintro σ ⟨hSigma, γ, hγ, τ, hτ, rfl⟩
    have hs : act2 γ.1 τ ∈ siegelProof g := arithmeticAction_mem_siegel4 hL2 γ hτ.1
    exact ⟨act2 γ.1 '' lieLocus 𝔩 τ₀, ⟨⟨⟨γ, rfl⟩, act2 γ.1 τ, Set.mem_image_of_mem _ hτ, hNbhdSpec ⟨hSigma, hs⟩⟩,
      γ, hγ, rfl⟩, Set.mem_image_of_mem _ hτ⟩
  refine ⟨fun τ hτ hTauSub => ?_, fun liePrime τ' hN' hsub => ?_⟩
  · obtain ⟨O, K, hO, hTauMem18, hKc, hKs, hNbhdSpec⟩ := (hLocalCharts g).2.2.2.2 τ hτ
    obtain ⟨𝒳, hCurve, hDataZ, hcov⟩ := hCompact O K hKc hKs hNbhdSpec
    have hClosure : τ ∈ closure (⋃₀ 𝒳) := closure_mono hcov (hO.inter_closure ⟨hTauMem18, hTauSub⟩)
    rw [hCurve.closure_sUnion, Set.mem_iUnion₂] at hClosure
    obtain ⟨Z, hZMem, hZMem2⟩ := hClosure
    obtain ⟨γ, hγ, rfl⟩ := hDataZ Z hZMem
    obtain ⟨gamma5, hGammaMem10, heq⟩ := exists_lie_image_of_action hL2 lieTransport hN γ
    rw [heq] at hZMem2
    have hmem := (hAux g gamma5 _ hGammaMem10).2.2.1 τ hτ hZMem2
    rw [← heq] at hmem
    obtain ⟨τ'', hTauMem, rfl⟩ := hmem
    exact ⟨γ, hγ, τ'', hTauMem, rfl⟩
  · obtain ⟨O, K, hO, hTauMem18, hKc, hKs, hNbhdSpec⟩ := (hLocalCharts g).2.2.2.2 τ' hN'.1
    obtain ⟨𝒳, hCurve, hDataZ, hcov⟩ := hCompact O K hKc hKs hNbhdSpec
    have hws : ∀ Z ∈ 𝒳, ∃ gamma5 τ'', TorsionMatrixCompatibility gamma5 τ'' ∧ Z = lieLocus gamma5 τ'' := by
      intro Z hZMem
      obtain ⟨γ, -, rfl⟩ := hDataZ Z hZMem
      obtain ⟨gamma5, hGammaMem10, heq⟩ := exists_lie_image_of_action hL2 lieTransport hN γ
      exact ⟨gamma5, _, hGammaMem10, heq⟩
    obtain ⟨Z, hZMem, hZProp⟩ := (hAux g liePrime τ' hN').2.2.2.2 O 𝒳 hO hTauMem18 hCurve hws
      fun σ hσ => hcov ⟨hσ.1, hsub hσ.2⟩
    obtain ⟨γ, hγ, rfl⟩ := hDataZ Z hZMem
    exact ⟨γ, hγ, hZProp⟩

end Siegel2
