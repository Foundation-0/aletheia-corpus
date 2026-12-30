import Mathlib
import ZilberPink.Siegel.SiegelMethodStatements
import ZilberPink.Siegel.WeaklySpecial.ThetaTransformation
import ZilberPink.Siegel.WeaklySpecial.HolomorphicChart
import ZilberPink.Siegel.WeaklySpecial.IdentityTheorem
import ZilberPink.Siegel.WeaklySpecial.CuspDecay
import ZilberPink.Siegel.WeaklySpecial.GridVanishing
import ZilberPink.Siegel.WeaklySpecial.ConeImmersion

set_option autoImplicit false

namespace SiegelZilberPink
open Matrix Complex Filter Topology

variable {g : ℕ}

private lemma chi_eq_of_thetaNull_eq_smul {M : ℕ} {τ τ' : Pt g} {t : ℂ} (T : Finset (LevelCharacteristic g M))
    (h : thetaNull₂ M τ' = t • thetaNull₂ M τ) : chi M T τ' = t ^ T.card * chi M T τ := by
  simp only [chi, h, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]

private lemma norm_chi_le {M : ℕ} (T : Finset (LevelCharacteristic g M)) (τ : Pt g) :
    ‖chi M T τ‖ ≤ ‖thetaNull₂ M τ‖ ^ T.card := by
  rw [chi, norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (thetaNull₂ M τ) i

private lemma holomorphicOnSiegel_thetaProduct_of_forall {M : ℕ} (hθ : ∀ i, HolomorphicOnSiegel fun τ : Pt g => thetaNull₂ M τ i)
    (T : Finset (LevelCharacteristic g M)) : HolomorphicOnSiegel (chi M T) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [HolomorphicOnSiegel, chi, differentiableOn_const]
  | insert i T hi ih =>
    simp only [HolomorphicOnSiegel, chi, Finset.prod_insert hi] at ih ⊢
    exact (hθ i).mul ih

private theorem dim_of_leaves (h2 : A2) (h3 : A3) (h4 : A4) (h5 : A5) (h6 : A6) (h8 : A8) : SiegelUniquenessEstimate := by
  classical
  intro g M 𝒯 hL 𝔩 τ₀ hN
  obtain ⟨-, -, -, c', -, -, -, -, -, -, hB⟩ := id hL
  have hτ₀ : τ₀ ∈ siegel g := hN.1
  have hws : ws 𝔩 τ₀ ⊆ siegel g := fun τ hτ => hτ.1
  obtain ⟨T, hT, hTne⟩ := hB.chi τ₀ hτ₀
  have hcard : T.card = 4 ^ g := hB.card T hT
  obtain ⟨K, hKws, hKc, hK⟩ := h5 g M 𝒯 hL 𝔩 τ₀ hN T hT
  obtain ⟨D, Φ, hΦ⟩ := h3 g 𝔩 τ₀ hN
  obtain ⟨Ψ, hΨc, hΨΦ⟩ := hΦ.inv
  have hΦD : ∀ x ∈ D, Φ x ∈ ws 𝔩 τ₀ := fun x hx => hΦ.img ▸ Set.mem_image_of_mem Φ hx
  obtain ⟨hstab, -, -, hnz, -⟩ := h2 g M 𝒯 hL
  have hΦhol := (h8 g M 𝒯 hL (ws 𝔩 τ₀) τ₀ _ D Φ hws hΦ).1
  have hθ : ∀ i, HolomorphicOnSiegel fun τ : Pt g => thetaNull₂ M τ i := hB.hol
  have hwc : ContinuousOn (fun x => ‖thetaNull₂ M (Φ x)‖) D :=
    (continuousOn_pi.2 fun i => (hΦhol _ (hθ i)).continuousOn).norm
  have hwpos : ∀ x ∈ D, 0 < ‖thetaNull₂ M (Φ x)‖ := fun x hx =>
    norm_pos_iff.2 (hnz _ (hws (hΦD x hx)))
  have hK'D : Ψ '' K ⊆ D := by
    rintro _ ⟨τ, hτ, rfl⟩
    have hτ' : τ ∈ Φ '' D := by rw [hΦ.img]; exact hKws hτ
    obtain ⟨x, hx, rfl⟩ := hτ'
    rw [hΨΦ x hx]
    exact hx
  have hK'c : IsCompact (Ψ '' K) := hKc.image_of_continuousOn (hΨc.mono (hKws.trans hws))
  obtain ⟨C₆, hC₆⟩ := h6 _ D (Ψ '' K) _ hΦ.op hK'c hK'D hwc hwpos
  refine ⟨C₆ * (4 ^ g + 1) ^ md 𝔩 τ₀, fun k => ?_⟩
  obtain ⟨E₀, hE₀D, hE₀card, hE₀⟩ := hC₆ (4 ^ g * (k + 1) + k)
  refine ⟨E₀.image Φ, ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩
    exact hΦD x (hE₀D hx)
  · refine Finset.card_image_le.trans (hE₀card.trans (le_of_eq ?_))
    rw [show 4 ^ g * (k + 1) + k + 1 = (4 ^ g + 1) * (k + 1) by ring, mul_pow, mul_assoc]
  intro u hu hE
  have hf1 := hΦhol _ ((holomorphicOnSiegel_thetaProduct_of_forall hθ T).pow (k + 1))
  have hf2 := hΦhol _ hu.hol
  have hzero : ∀ x ∈ E₀, chi M T (Φ x) ^ (k + 1) * u (Φ x) = 0 := fun x hx => by
    rw [hE (Φ x) (Finset.mem_image_of_mem Φ hx), mul_zero]
  have halve : ∀ s : ℝ, 0 ≤ s → (∀ τ ∈ ws 𝔩 τ₀,
      ‖chi M T τ ^ (k + 1) * u τ‖ ≤ s * ‖thetaNull₂ M τ‖ ^ (4 ^ g * (k + 1) + k)) →
      ∀ τ ∈ ws 𝔩 τ₀, ‖chi M T τ ^ (k + 1) * u τ‖ ≤ s / 2 * ‖thetaNull₂ M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro s hs hPs τ hτ
    rcases hK k u s hu hs hPs τ hτ with ⟨γ, hγ, τ', hτ', rfl⟩ | h
    · have hτ'' : τ' ∈ Φ '' D := by rw [hΦ.img]; exact hKws hτ'
      obtain ⟨x, hx, rfl⟩ := hτ''
      have hxs : Φ x ∈ siegel g := hws (hΦD x hx)
      have key : ‖chi M T (Φ x) ^ (k + 1) * u (Φ x)‖ ≤
          s / 2 * ‖thetaNull₂ M (Φ x)‖ ^ (4 ^ g * (k + 1) + k) :=
        hE₀ (fun y => chi M T (Φ y) ^ (k + 1) * u (Φ y)) s (hf1.mul hf2) hzero
          (fun y hy => hPs (Φ y) (hΦD y hy)) x ⟨Φ x, hτ', hΨΦ x hx⟩
      obtain ⟨t, -, ht⟩ := (hstab γ).1 hγ (Φ x) hxs
      have e1 : chi M T (act γ.1 (Φ x)) ^ (k + 1) * u (act γ.1 (Φ x)) =
          t ^ (4 ^ g * (k + 1) + k) * (chi M T (Φ x) ^ (k + 1) * u (Φ x)) := by
        rw [chi_eq_of_thetaNull_eq_smul T ht, hu.inv _ hxs _ (hws hτ) t ht, hcard]
        generalize 4 ^ g = N
        ring
      rw [e1, ht, norm_mul, norm_smul, norm_pow, mul_pow]
      calc ‖t‖ ^ (4 ^ g * (k + 1) + k) * ‖chi M T (Φ x) ^ (k + 1) * u (Φ x)‖
          ≤ ‖t‖ ^ (4 ^ g * (k + 1) + k) * (s / 2 * ‖thetaNull₂ M (Φ x)‖ ^ (4 ^ g * (k + 1) + k)) :=
            mul_le_mul_of_nonneg_left key (by positivity)
        _ = _ := by ring
    · exact h
  obtain ⟨Cu, hCu⟩ := hu.bdd
  have hP0 : ∀ τ ∈ ws 𝔩 τ₀,
      ‖chi M T τ ^ (k + 1) * u τ‖ ≤ max Cu 0 * ‖thetaNull₂ M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro τ hτ
    have h1 : ‖chi M T τ‖ ≤ ‖thetaNull₂ M τ‖ ^ (4 ^ g) := hcard ▸ norm_chi_le T τ
    rw [norm_mul, norm_pow]
    calc ‖chi M T τ‖ ^ (k + 1) * ‖u τ‖
        ≤ (‖thetaNull₂ M τ‖ ^ (4 ^ g)) ^ (k + 1) * (max Cu 0 * ‖thetaNull₂ M τ‖ ^ k) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
            ((hCu τ (hws hτ)).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = max Cu 0 * ‖thetaNull₂ M τ‖ ^ (4 ^ g * (k + 1) + k) := by
          rw [← pow_mul, pow_add]
          ring
  have hPj : ∀ j : ℕ, ∀ τ ∈ ws 𝔩 τ₀,
      ‖chi M T τ ^ (k + 1) * u τ‖ ≤ max Cu 0 / 2 ^ j * ‖thetaNull₂ M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro j
    induction j with
    | zero => simpa using hP0
    | succ j ih =>
      have := halve _ (by positivity) ih
      simpa [pow_succ, div_div] using this
  have hF0 : ∀ τ ∈ ws 𝔩 τ₀, chi M T τ ^ (k + 1) * u τ = 0 := by
    intro τ hτ
    have hlim : Tendsto (fun j : ℕ => max Cu 0 / 2 ^ j * ‖thetaNull₂ M τ‖ ^ (4 ^ g * (k + 1) + k))
        atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := max Cu 0)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).mul_const
        (‖thetaNull₂ M τ‖ ^ (4 ^ g * (k + 1) + k))
      rwa [zero_mul] at this
    exact norm_le_zero_iff.1 (ge_of_tendsto' hlim fun j => hPj j τ hτ)
  intro τ hτ
  have hτ' : τ ∈ Φ '' D := by rw [hΦ.img]; exact hτ
  obtain ⟨x, hx, rfl⟩ := hτ'
  rcases (h4 _ D _ hΦ.op hΦ.conv hf1).2 _ hf2 (fun y hy => hF0 _ (hΦD y hy)) with h | h
  · exact absurd (h 0 hΦ.zero) (by rw [hΦ.val]; exact pow_ne_zero _ hTne)
  · exact h x hx

theorem siegelUniquenessEstimate_holds : SiegelUniquenessEstimate :=
  dim_of_leaves A2_holds exists_holomorphicChart_weaklySpecial identity_theorem_convex_open form_decay_in_cusp_weaklySpecial siegel_vanishing_estimate coneMap_isImmersion

end SiegelZilberPink
