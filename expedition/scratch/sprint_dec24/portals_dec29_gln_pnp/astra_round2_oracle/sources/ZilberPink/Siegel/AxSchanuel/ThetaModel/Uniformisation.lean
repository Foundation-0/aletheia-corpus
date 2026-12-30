import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.ThetaModel
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex Filter Topology Metric

variable {g : ℕ}

private theorem chi_eq_pow_card_mul_of_thetaNull_eq_smul (M : ℕ) (T : Finset (LevelCharacteristic g M)) (τ τ' : Pt g) (s : ℂ)
    (h : thetaNull₂ M τ' = s • thetaNull₂ M τ) : chi M T τ' = s ^ T.card * chi M T τ := by
  unfold chi
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

private theorem analyticOnNhd_thetaNull (m0c : M0c) (M : ℕ) (c : LevelCharacteristic g M) :
    AnalyticOnNhd ℂ (fun v : SymmetricCoordinateSpace g => thetaNull₂ M (sym v) c) (HS g) :=
  (m0c g fun i => ((c i : ℕ) : ℚ) / M).1.1

private theorem analyticOnNhd_chi (m0c : M0c) (M : ℕ) (T : Finset (LevelCharacteristic g M)) :
    AnalyticOnNhd ℂ (fun v : SymmetricCoordinateSpace g => chi M T (sym v)) (HS g) := fun v hv => by
  unfold chi
  exact Finset.analyticAt_fun_prod T fun c _ => analyticOnNhd_thetaNull m0c M c v hv

private theorem continuousOn_thetaNull (m0c : M0c) (M : ℕ) :
    ContinuousOn (fun v : SymmetricCoordinateSpace g => thetaNull₂ M (sym v)) (HS g) :=
  continuousOn_pi.2 fun c => (analyticOnNhd_thetaNull m0c M c).continuousOn

private theorem continuous_upperTriangleCoords : Continuous (upperTriangleCoords (g := g)) := by
  unfold upperTriangleCoords
  fun_prop

theorem M2_of_holds : M2_of := by
  intro a2 loc j2 j2g j3 m0c m3 g M 𝒯 hL c₀ T hT
  have hcard : T.card = 4 ^ g := by
    obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL
    exact hB.card T hT
  refine ⟨⟨stab g M, ThetaModelDomain M c₀ T, thetaAffineCoord M c₀ T, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · have h1 := (analyticOnNhd_thetaNull m0c M c₀).continuousOn
    have h2 := (analyticOnNhd_chi m0c M T).continuousOn
    have h := (h1.mul h2).isOpen_inter_preimage (j3 g).1 (isOpen_compl_singleton (x := (0 : ℂ)))
    convert h using 1
    ext v
    simp only [ThetaModelDomain, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_singleton_iff,
      Pi.mul_apply, mul_ne_zero_iff]
  · intro γ _ v hv
    exact ((j2 g).2.2.2 γ v hv.1).1
  · intro γ hγ v hv
    obtain ⟨hvH, h0, hχ⟩ := hv
    have hd := (j2 g).2.2.2 γ v hvH
    have hsym : sym (actV γ v) = act γ.1 (sym v) := ((j2g g v).2 γ hd.1).2.1
    obtain ⟨s, hs, hsv⟩ := ((a2 g M 𝒯 hL).1 γ).1 hγ (sym v) hvH
    have hn : thetaNull₂ M (sym (actV γ v)) = s • thetaNull₂ M (sym v) := by rw [hsym, hsv]
    have hχ' := chi_eq_pow_card_mul_of_thetaNull_eq_smul M T _ _ s hn
    have hc0 : thetaNull₂ M (sym (actV γ v)) c₀ = s * thetaNull₂ M (sym v) c₀ := by rw [hn]; rfl
    refine ⟨⟨hd.2.1, ?_, ?_⟩, ?_⟩
    · rw [hc0]; exact mul_ne_zero hs h0
    · rw [hχ']; exact mul_ne_zero (pow_ne_zero _ hs) hχ
    · funext j
      cases j with
      | none =>
        simp only [thetaAffineCoord, Option.elim, hc0, hχ', hcard]
        rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hs)]
      | some c =>
        simp only [thetaAffineCoord, Option.elim, ratio, hn, Pi.smul_apply, smul_eq_mul]
        rw [mul_div_mul_left _ _ hs]
  · intro v hv
    obtain ⟨hvH, h0, hχ⟩ := hv
    rw [analyticAt_pi_iff]
    intro j
    cases j with
    | none =>
      exact ((analyticOnNhd_thetaNull m0c M c₀ v hvH).pow _).div (analyticOnNhd_chi m0c M T v hvH) hχ
    | some c =>
      exact (analyticOnNhd_thetaNull m0c M c v hvH).div (analyticOnNhd_thetaNull m0c M c₀ v hvH) h0
  · intro v hv
    obtain ⟨f, hf⟩ := m3 g M 𝒯 hL c₀ v hv.1 hv.2.1
    exact ⟨fun p => some (f p), hf⟩
  · intro K hK
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
    set R : ℝ := max R₀ 1
    have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨K₀, hK₀s, hK₀c, hK₀⟩ := loc g M 𝒯 hL (R ^ (4 ^ g + 1))⁻¹ (by positivity)
    have hS : IsCompact (upperTriangleCoords '' K₀) := hK₀c.image continuous_upperTriangleCoords
    have hSH : upperTriangleCoords '' K₀ ⊆ HS g := by
      rintro _ ⟨τ, hτ, rfl⟩
      show sym (upperTriangleCoords τ) ∈ siegel g
      rw [(j2 g).1 τ (hK₀s hτ)]
      exact hK₀s hτ
    let F : SymmetricCoordinateSpace g → ℝ := fun w => (R * ‖thetaNull₂ M (sym w) c₀‖ - ‖thetaNull₂ M (sym w)‖) ⊓
      (R * ‖chi M T (sym w)‖ - ‖thetaNull₂ M (sym w) c₀‖ ^ 4 ^ g)
    have hF : ContinuousOn F (HS g) := by
      have h1 := (analyticOnNhd_thetaNull m0c M c₀).continuousOn
      have h2 := (analyticOnNhd_chi m0c M T).continuousOn
      have h3 := continuousOn_thetaNull m0c M (g := g)
      exact ContinuousOn.inf ((continuousOn_const.mul h1.norm).sub h3.norm)
        ((continuousOn_const.mul h2.norm).sub (h1.norm.pow _))
    refine ⟨upperTriangleCoords '' K₀ ∩ F ⁻¹' Set.Ici 0, ?_, ?_, ?_⟩
    · rintro w ⟨hw, hFw⟩
      have hwH := hSH hw
      simp only [F, Set.mem_preimage, Set.mem_Ici, le_inf_iff, sub_nonneg] at hFw
      obtain ⟨hθ, hχ⟩ := hFw
      have hne : thetaNull₂ M (sym w) ≠ 0 := (a2 g M 𝒯 hL).2.2.2.1 (sym w) hwH
      have h0 : thetaNull₂ M (sym w) c₀ ≠ 0 := by
        intro h
        rw [h, norm_zero, mul_zero] at hθ
        exact hne (norm_le_zero_iff.1 hθ)
      refine ⟨hwH, h0, fun h => ?_⟩
      rw [h, norm_zero, mul_zero] at hχ
      have hz : ‖thetaNull₂ M (sym w) c₀‖ ^ 4 ^ g = 0 := le_antisymm hχ (by positivity)
      exact h0 (norm_eq_zero.1 ((pow_eq_zero_iff').1 hz).1)
    · exact hS.of_isClosed_subset
        (ContinuousOn.preimage_isClosed_of_isClosed (hF.mono hSH) hS.isClosed isClosed_Ici)
        Set.inter_subset_left
    · intro v hv hxK
      obtain ⟨hvH, h0, hχ⟩ := hv
      have hb : ∀ j, ‖thetaAffineCoord M c₀ T v j‖ ≤ R := fun j =>
        (norm_le_pi_norm _ j).trans ((hR₀ _ hxK).trans (le_max_left _ _))
      have hθ : ‖thetaNull₂ M (sym v)‖ ≤ R * ‖thetaNull₂ M (sym v) c₀‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
        have := hb (some c)
        simp only [thetaAffineCoord, Option.elim, ratio, norm_div] at this
        rwa [div_le_iff₀ (norm_pos_iff.2 h0)] at this
      have hχb : ‖thetaNull₂ M (sym v) c₀‖ ^ 4 ^ g ≤ R * ‖chi M T (sym v)‖ := by
        have := hb none
        simp only [thetaAffineCoord, Option.elim, norm_div, norm_pow] at this
        rwa [div_le_iff₀ (norm_pos_iff.2 hχ)] at this
      have hε : (R ^ (4 ^ g + 1))⁻¹ * ‖thetaNull₂ M (sym v)‖ ^ 4 ^ g ≤ ‖chi M T (sym v)‖ := by
        rw [inv_mul_le_iff₀ (by positivity)]
        calc ‖thetaNull₂ M (sym v)‖ ^ 4 ^ g ≤ (R * ‖thetaNull₂ M (sym v) c₀‖) ^ 4 ^ g :=
              pow_le_pow_left₀ (norm_nonneg _) hθ _
          _ = R ^ 4 ^ g * ‖thetaNull₂ M (sym v) c₀‖ ^ 4 ^ g := mul_pow _ _ _
          _ ≤ R ^ 4 ^ g * (R * ‖chi M T (sym v)‖) :=
              mul_le_mul_of_nonneg_left hχb (by positivity)
          _ = R ^ (4 ^ g + 1) * ‖chi M T (sym v)‖ := by ring
      obtain ⟨γ, hγ, τ', hτ'K, hτ⟩ := hK₀ T hT (sym v) hvH hε
      have hτ's := hK₀s hτ'K
      have hw : sym (upperTriangleCoords τ') = τ' := (j2 g).1 τ' hτ's
      have hwH : upperTriangleCoords τ' ∈ HS g := by
        show sym (upperTriangleCoords τ') ∈ siegel g
        rw [hw]
        exact hτ's
      have hact : actV γ (upperTriangleCoords τ') = v := by
        unfold actV
        rw [hw, ← hτ]
        exact ((j2 g).2.1 v).1
      refine ⟨γ⁻¹, inv_mem hγ, ?_⟩
      have hinv : actV γ⁻¹ v = upperTriangleCoords τ' := by
        rw [← hact, ← ((j2 g).2.2.2 γ (upperTriangleCoords τ') hwH).2.2.2 γ⁻¹, inv_mul_cancel, (j2 g).2.2.1 _ hwH]
      rw [hinv]
      obtain ⟨s, hs, hsv⟩ := ((a2 g M 𝒯 hL).1 γ).1 hγ τ' hτ's
      rw [← hτ] at hsv
      have hχs := chi_eq_pow_card_mul_of_thetaNull_eq_smul M T _ _ s hsv
      have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs
      refine ⟨⟨τ', hτ'K, rfl⟩, ?_⟩
      simp only [F, Set.mem_preimage, Set.mem_Ici, le_inf_iff, sub_nonneg]
      rw [hw]
      rw [hsv, norm_smul, Pi.smul_apply, smul_eq_mul, norm_mul] at hθ
      rw [hsv, hχs, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_pow, hcard, mul_pow] at hχb
      constructor
      · refine le_of_mul_le_mul_left ?_ hs0
        calc ‖s‖ * ‖thetaNull₂ M τ'‖ ≤ R * (‖s‖ * ‖thetaNull₂ M τ' c₀‖) := hθ
          _ = ‖s‖ * (R * ‖thetaNull₂ M τ' c₀‖) := by ring
      · refine le_of_mul_le_mul_left ?_ (pow_pos hs0 (4 ^ g))
        calc ‖s‖ ^ 4 ^ g * ‖thetaNull₂ M τ' c₀‖ ^ 4 ^ g ≤ R * (‖s‖ ^ 4 ^ g * ‖chi M T τ'‖) := hχb
          _ = ‖s‖ ^ 4 ^ g * (R * ‖chi M T τ'‖) := by ring

end SiegelZilberPink.AxSchanuelOnArc
