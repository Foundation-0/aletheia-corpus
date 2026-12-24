/- Reading edition
Uses homogeneity, norm bounds, and holomorphy of theta monomial products to find finite
point sets of polynomial size in the weight on which restricted bounded forms vanishing
must vanish identically.
-/

import Mathlib
import P.SpecialSubvarieties.C.CuspHalvingEstimateForThetaProducts
import P.Siegel.T.ThetaLevelGroupStructure
import P.Siegel.H.HolomorphicChartsForWeakLoci
import P.Siegel.I.IdentityTheoremOnConvexDomains
import P.Siegel.M.MultivariateSchwarzInterpolationBound
import P.Siegel.C.ChartPullbackAndConeImmersion

set_option autoImplicit false

namespace Siegel4.commonModelFieldGenerator
open Matrix Complex Filter Topology Siegel2

variable {g : ℕ} {Δ : Subgroup (SubFamily g)}

private lemma ratIndicator_scale {M : ℕ} {τ τ' : CoordinateFamily g} {t : ℂ} (T : Finset (LayeredIndex g M))
    (h : thetaConstantAtLevel M τ' = t • thetaConstantAtLevel M τ) : ratIndicator M T τ' = t ^ T.card * ratIndicator M T τ := by
  simp only [ratIndicator, h, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]

private lemma ratIndicator_norm_le {M : ℕ} (T : Finset (LayeredIndex g M)) (τ : CoordinateFamily g) :
    ‖ratIndicator M T τ‖ ≤ ‖thetaConstantAtLevel M τ‖ ^ T.card := by
  rw [ratIndicator, norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (thetaConstantAtLevel M τ) i

private lemma ratIndicator_holomorphic {M : ℕ} (hθ : ∀ i, IsHolomorphicOnSiegel fun τ : CoordinateFamily g => thetaConstantAtLevel M τ i)
    (T : Finset (LayeredIndex g M)) : IsHolomorphicOnSiegel (ratIndicator M T) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [IsHolomorphicOnSiegel, ratIndicator, differentiableOn_const]
  | insert i T hi ih =>
    simp only [IsHolomorphicOnSiegel, ratIndicator, Finset.prod_insert hi] at ih ⊢
    exact (hθ i).mul ih

theorem exists_interpolation_set {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hL : GradingRep g M 𝒯) {𝔩 : Lie g} {τ₀ : CoordinateFamily g} (hN : TorsionMatrixCompatibility 𝔩 τ₀)
    (hΔ : AdmissibleSubgroup M (lieLocus 𝔩 τ₀) Δ) : ∃ C : ℕ, ∀ k : ℕ, ∃ E : Finset (CoordinateFamily g), ↑E ⊆ lieLocus 𝔩 τ₀ ∧ E.card ≤ C * (k + 1) ^ hFinMod 𝔩 τ₀ ∧
      ∀ u, IsRestrictedBoundedForm (lieLocus 𝔩 τ₀) Δ M k u → (∀ τ ∈ E, u τ = 0) → ∀ τ ∈ lieLocus 𝔩 τ₀, u τ = 0 := by
  classical
  have h2 := theta_level_group_properties
  have h3 := exists_holomorphic_locus_chart
  have h4 := transcendence_derivations
  have hPrev := jacobian_transfer2
  have hAux := chart_pullback_and_cone_immersion
  obtain ⟨-, -, -, c', -, -, -, -, -, -, hB⟩ := id hL
  have hTau0Mem : τ₀ ∈ siegelProof g := hN.1
  have hws : lieLocus 𝔩 τ₀ ⊆ siegelProof g := fun τ hτ => hτ.1
  obtain ⟨T, hT, hTSpec⟩ := hB.ratIndicator τ₀ hTau0Mem
  have hcard : T.card = 4 ^ g := hB.card T hT
  obtain ⟨K, hKPos, hKc, hK⟩ := cusp_of_orders_11223 hL hN hΔ hT
  obtain ⟨D, Φ, hΦ⟩ := h3 g 𝔩 τ₀ hN
  obtain ⟨Ψ, hPsiCont, hPsiInv⟩ := hΦ.inv
  have hPhiMem : ∀ x ∈ D, Φ x ∈ lieLocus 𝔩 τ₀ := fun x hx => hΦ.commutant_bound_of_pow_sub ▸ Set.mem_image_of_mem Φ hx
  obtain ⟨hstab, -, -, hnz, -⟩ := h2 g M 𝒯 hL
  have hImg := (hAux g M 𝒯 hL (lieLocus 𝔩 τ₀) τ₀ _ D Φ hws hΦ).1
  have hθ : ∀ i, IsHolomorphicOnSiegel fun τ : CoordinateFamily g => thetaConstantAtLevel M τ i := hB.holomorphic
  have hwc : ContinuousOn (fun x => ‖thetaConstantAtLevel M (Φ x)‖) D :=
    (continuousOn_pi.2 fun i => (hImg _ (hθ i)).continuousOn).norm
  have hNormPos : ∀ x ∈ D, 0 < ‖thetaConstantAtLevel M (Φ x)‖ := fun x hx =>
    norm_pos_iff.2 (hnz _ (hws (hPhiMem x hx)))
  have hImgSub : Ψ '' K ⊆ D := by
    rintro _ ⟨τ, hτ, rfl⟩
    have hτ' : τ ∈ Φ '' D := by rw [hΦ.commutant_bound_of_pow_sub]; exact hKPos hτ
    obtain ⟨x, hx, rfl⟩ := hτ'
    rw [hPsiInv x hx]
    exact hx
  have hImgCompact : IsCompact (Ψ '' K) := hKc.image_of_continuousOn (hPsiCont.mono (hKPos.trans hws))
  obtain ⟨C₆, hC6Spec⟩ := hPrev _ D (Ψ '' K) _ hΦ.op hImgCompact hImgSub hwc hNormPos
  refine ⟨C₆ * (4 ^ g + 1) ^ hFinMod 𝔩 τ₀, fun k => ?_⟩
  obtain ⟨E₀, hE0Sub, hE0Card, hE0Dense⟩ := hC6Spec (4 ^ g * (k + 1) + k)
  refine ⟨E₀.image Φ, ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩
    exact hPhiMem x (hE0Sub hx)
  · refine Finset.card_image_le.trans (hE0Card.trans (le_of_eq ?_))
    rw [show 4 ^ g * (k + 1) + k + 1 = (4 ^ g + 1) * (k + 1) by ring, mul_pow, mul_assoc]
  intro u hu hE
  have hf1 := hImg _ ((ratIndicator_holomorphic hθ T).pow (k + 1))
  have hf2 := differentiableOn_comp_chart hΦ hu.holomorphic
  have hVanish : ∀ x ∈ E₀, ratIndicator M T (Φ x) ^ (k + 1) * u (Φ x) = 0 := fun x hx => by
    rw [hE (Φ x) (Finset.mem_image_of_mem Φ hx), mul_zero]
  have hDecay : ∀ s : ℝ, 0 ≤ s → (∀ τ ∈ lieLocus 𝔩 τ₀,
      ‖ratIndicator M T τ ^ (k + 1) * u τ‖ ≤ s * ‖thetaConstantAtLevel M τ‖ ^ (4 ^ g * (k + 1) + k)) →
      ∀ τ ∈ lieLocus 𝔩 τ₀, ‖ratIndicator M T τ ^ (k + 1) * u τ‖ ≤ s / 2 * ‖thetaConstantAtLevel M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro s hs hPs τ hτ
    rcases hK k u s hu hs hPs τ hτ with ⟨γ, hγ, τ', hτ', rfl⟩ | h
    · have hTauMem : τ' ∈ Φ '' D := by rw [hΦ.commutant_bound_of_pow_sub]; exact hKPos hτ'
      obtain ⟨x, hx, rfl⟩ := hTauMem
      have hxs : Φ x ∈ siegelProof g := hws (hPhiMem x hx)
      have key : ‖ratIndicator M T (Φ x) ^ (k + 1) * u (Φ x)‖ ≤
          s / 2 * ‖thetaConstantAtLevel M (Φ x)‖ ^ (4 ^ g * (k + 1) + k) :=
        hE0Dense (fun y => ratIndicator M T (Φ y) ^ (k + 1) * u (Φ y)) s (hf1.mul hf2) hVanish
          (fun y hy => hPs (Φ y) (hPhiMem y hy)) x ⟨Φ x, hτ', hPsiInv x hx⟩
      obtain ⟨t, -, ht⟩ := (hstab γ).1  (hΔ.le hγ) (Φ x) hxs
      have e1 : ratIndicator M T (act2 γ.1 (Φ x)) ^ (k + 1) * u (act2 γ.1 (Φ x)) =
          t ^ (4 ^ g * (k + 1) + k) *   (ratIndicator M T (Φ x) ^ (k + 1) * u (Φ x)) := by
        rw [ratIndicator_scale T ht,               hu.inv _ (hPhiMem x hx) _ hτ t ⟨⟨γ, hγ, rfl⟩, ht⟩, hcard]
        generalize 4 ^ g = N
        ring
      rw [e1, ht, norm_mul, norm_smul,  norm_pow, mul_pow]
      calc ‖t‖ ^ (4 ^ g * (k + 1) + k)  * ‖ratIndicator M T (Φ x) ^ (k + 1) * u (Φ x)‖
          ≤ ‖t‖ ^ (4 ^ g * (k + 1) +    k) * (s / 2 * ‖thetaConstantAtLevel M (Φ x)‖ ^ (4 ^ g * (k + 1) + k)) :=
            mul_le_mul_of_nonneg_left   key (by positivity)
        _ = _ := by ring
    · exact h
  obtain ⟨boundC, hBdd⟩ := hu.bdd
  have hP0 : ∀ τ ∈ lieLocus 𝔩 τ₀,
      ‖ratIndicator M T τ ^ (k + 1) * u τ‖ ≤ max boundC 0 * ‖thetaConstantAtLevel M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro τ hτ
    have h1 : ‖ratIndicator M T τ‖ ≤ ‖thetaConstantAtLevel M τ‖ ^ (4 ^ g) := hcard ▸ ratIndicator_norm_le T τ
    rw [norm_mul, norm_pow]
    calc ‖ratIndicator M T τ‖ ^ (k + 1) * ‖u τ‖
        ≤ (‖thetaConstantAtLevel M τ‖ ^ (4 ^ g)) ^ (k + 1) * (max boundC 0 * ‖thetaConstantAtLevel M τ‖ ^ k) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
            ((hBdd τ hτ).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = max boundC 0 * ‖thetaConstantAtLevel M τ‖ ^ (4 ^ g * (k + 1) + k) := by
          rw [← pow_mul, pow_add]
          ring
  have hBoundJ : ∀ j : ℕ, ∀ τ ∈ lieLocus 𝔩 τ₀,
      ‖ratIndicator M T τ ^ (k + 1) * u τ‖ ≤ max boundC 0 / 2 ^ j * ‖thetaConstantAtLevel M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro j
    induction j with
    | zero => simpa using hP0
    | succ j ih =>
      have := hDecay _ (by positivity) ih
      simpa [pow_succ, div_div] using this
  have hF0 : ∀ τ ∈ lieLocus 𝔩 τ₀, ratIndicator M T τ ^ (k + 1) * u τ = 0 := by
    intro τ hτ
    have hlim : Tendsto (fun j : ℕ => max boundC 0 / 2 ^ j * ‖thetaConstantAtLevel M τ‖ ^ (4 ^ g * (k + 1) + k))
        atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := max boundC 0)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).mul_const
        (‖thetaConstantAtLevel M τ‖ ^ (4 ^ g * (k + 1) + k))
      rwa [zero_mul] at this
    exact norm_le_zero_iff.1 (ge_of_tendsto' hlim fun j => hBoundJ j τ hτ)
  intro τ hτ
  have hτ' : τ ∈ Φ '' D := by rw [hΦ.commutant_bound_of_pow_sub]; exact hτ
  obtain ⟨x, hx, rfl⟩ := hτ'
  rcases (h4 _ D _ hΦ.op hΦ.conv hf1).2 _ hf2 (fun y hy => hF0 _ (hPhiMem y hy)) with h | h
  · exact absurd (h 0 hΦ.zero) (by rw [hΦ.val]; exact pow_ne_zero _ hTSpec)
  · exact h x hx

end Siegel4.commonModelFieldGenerator
