/- Reading edition
Proves scaling and analyticity properties of rational-characteristic theta products and
continuity of the theta vector, then combines them to assemble uniformization from theta
function inputs.
-/

import Mathlib
import P.Siegel.T.ThetaUniformizationAssembly
set_option autoImplicit false

noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex Filter Topology Metric

variable {g : ℕ}

private theorem ratIndicator_scale2 (M : ℕ) (T : Finset (LayeredIndex g M)) (τ τ' : CoordinateFamily g) (s : ℂ)
    (h : thetaConstantAtLevel M τ' = s • thetaConstantAtLevel M τ) : ratIndicator M T τ' = s ^ T.card * ratIndicator M T τ := by
  unfold ratIndicator
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

private theorem analyticOn_thetaNull_coord (hCommonInput : ThetaModerateGrowth) (M : ℕ) (c : LayeredIndex g M) :
    AnalyticOnNhd ℂ (fun v : Point3 g => thetaConstantAtLevel M (sym v) c) (heightSubmodule g) :=
  (hCommonInput g fun i => ((c i : ℕ) : ℚ) / M).1.1

private theorem analyticOn_ratIndicator (hCommonInput : ThetaModerateGrowth) (M : ℕ) (T : Finset (LayeredIndex g M)) :
    AnalyticOnNhd ℂ (fun v : Point3 g => ratIndicator M T (sym v)) (heightSubmodule g) := fun v hWitness => by
  unfold ratIndicator
  exact Finset.analyticAt_fun_prod T fun c _ => analyticOn_thetaNull_coord hCommonInput M c v hWitness

private theorem continuousOn_thetaVector (hCommonInput : ThetaModerateGrowth) (M : ℕ) :
    ContinuousOn (fun v : Point3 g => thetaConstantAtLevel M (sym v)) (heightSubmodule g) :=
  continuousOn_pi.2 fun c => (analyticOn_thetaNull_coord hCommonInput M c).continuousOn

private theorem continuous_symToCoords : Continuous (upperTriangularCoords (g := g)) := by
  unfold upperTriangularCoords
  fun_prop

theorem uniformization_from_theta_proof : conjugationReduction := by
  intro a2 loc hSum hAuxEstimate hCubic hCommonInput hSecondBound g M 𝒯 hL c₀ T hT
  have hcard : T.card = 4 ^ g := by
    obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL
    exact hB.card T hT
  refine ⟨⟨diagonal_equalizer_stable g M, SampleDomain M c₀ T, thetaCoordinates3 M c₀ T, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · have h1 := (analyticOn_thetaNull_coord hCommonInput M c₀).continuousOn
    have h2 := (analyticOn_ratIndicator hCommonInput M T).continuousOn
    have h := (h1.mul h2).isOpen_inter_preimage (hCubic g).1 (isOpen_compl_singleton (x := (0 : ℂ)))
    convert h using 1
    ext v
    simp only [SampleDomain, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_singleton_iff,
      Pi.mul_apply, mul_ne_zero_iff]
  · intro γ _ v hWitness
    exact ((hSum g).2.2.2 γ v hWitness.1).1
  · intro γ hγ v hWitness
    obtain ⟨hAnalytic31, h0, hχ⟩ := hWitness
    have hd := (hSum g).2.2.2 γ v hAnalytic31
    have hsym : sym (act5 γ v) = act2 γ.1 (sym v) := ((hAuxEstimate g v).2 γ hd.1).2.1
    obtain ⟨s, hs, hScalarEq2⟩ := ((a2 g M 𝒯 hL).1 γ).1 hγ (sym v) hAnalytic31
    have hn : thetaConstantAtLevel M (sym (act5 γ v)) = s • thetaConstantAtLevel M (sym v) := by rw [hsym, hScalarEq2]
    have hχ' := ratIndicator_scale2 M T _ _ s hn
    have hc0 : thetaConstantAtLevel M (sym (act5 γ v)) c₀ = s * thetaConstantAtLevel M (sym v) c₀ := by rw [hn]; rfl
    refine ⟨⟨hd.2.1, ?_, ?_⟩, ?_⟩
    · rw [hc0]; exact mul_ne_zero hs h0
    · rw [hχ']; exact mul_ne_zero (pow_ne_zero _ hs) hχ
    · funext j
      cases j with
      | none =>
        simp only [thetaCoordinates3, Option.elim, hc0, hχ', hcard]
        rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hs)]
      | some c =>
        simp only [thetaCoordinates3, Option.elim, valueRatio, hn, Pi.smul_apply, smul_eq_mul]
        rw [mul_div_mul_left _ _ hs]
  · intro v hWitness
    obtain ⟨hAnalytic31, h0, hχ⟩ := hWitness
    rw [analyticAt_pi_iff]
    intro j
    cases j with
    | none =>
      exact ((analyticOn_thetaNull_coord hCommonInput M c₀ v hAnalytic31).pow _).div (analyticOn_ratIndicator hCommonInput M T v hAnalytic31) hχ
    | some c =>
      exact (analyticOn_thetaNull_coord hCommonInput M c v hAnalytic31).div (analyticOn_thetaNull_coord hCommonInput M c₀ v hAnalytic31) h0
  · intro v hWitness
    obtain ⟨f, hf⟩ := hSecondBound g M 𝒯 hL c₀ v hWitness.1 hWitness.2.1
    exact ⟨fun p => some (f p), hf⟩
  · intro K hK
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
    set R : ℝ := max R₀ 1
    have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨K₀, hKCompact, hKCompact2, hK₀⟩ := loc g M 𝒯 hL (R ^ (4 ^ g + 1))⁻¹ (by positivity)
    have hS : IsCompact (upperTriangularCoords '' K₀) := hKCompact2.image continuous_symToCoords
    have hImageSubset : upperTriangularCoords '' K₀ ⊆ heightSubmodule g := by
      rintro _ ⟨τ, hτ, rfl⟩
      show sym (upperTriangularCoords τ) ∈ siegelProof g
      rw [(hSum g).1 τ (hKCompact hτ)]
      exact hKCompact hτ
    let F : Point3 g → ℝ := fun w => (R * ‖thetaConstantAtLevel M (sym w) c₀‖ - ‖thetaConstantAtLevel M (sym w)‖) ⊓
      (R * ‖ratIndicator M T (sym w)‖ - ‖thetaConstantAtLevel M (sym w) c₀‖ ^ 4 ^ g)
    have hF : ContinuousOn F (heightSubmodule g) := by
      have h1 := (analyticOn_thetaNull_coord hCommonInput M c₀).continuousOn
      have h2 := (analyticOn_ratIndicator hCommonInput M T).continuousOn
      have h3 := continuousOn_thetaVector hCommonInput M (g := g)
      exact ContinuousOn.inf ((continuousOn_const.mul h1.norm).sub h3.norm)
        ((continuousOn_const.mul h2.norm).sub (h1.norm.pow _))
    refine ⟨upperTriangularCoords '' K₀ ∩ F ⁻¹' Set.Ici 0, ?_, ?_, ?_⟩
    · rintro w ⟨hw, hWSecondCond⟩
      have hwH := hImageSubset hw
      simp only [F, Set.mem_preimage, Set.mem_Ici, le_inf_iff, sub_nonneg] at hWSecondCond
      obtain ⟨hθ, hχ⟩ := hWSecondCond
      have hSymValueNeZero : thetaConstantAtLevel M (sym w) ≠ 0 := (a2 g M 𝒯 hL).2.2.2.1 (sym w) hwH
      have h0 : thetaConstantAtLevel M (sym w) c₀ ≠ 0 := by
        intro h
        rw [h, norm_zero, mul_zero] at hθ
        exact hSymValueNeZero (norm_le_zero_iff.1 hθ)
      refine ⟨hwH, h0, fun h => ?_⟩
      rw [h, norm_zero, mul_zero] at hχ
      have hz : ‖thetaConstantAtLevel M (sym w) c₀‖ ^ 4 ^ g = 0 := le_antisymm hχ (by positivity)
      exact h0 (norm_eq_zero.1 ((pow_eq_zero_iff').1 hz).1)
    · exact hS.of_isClosed_subset
        (ContinuousOn.preimage_isClosed_of_isClosed (hF.mono hImageSubset) hS.isClosed isClosed_Ici)
        Set.inter_subset_left
    · intro v hWitness hxK
      obtain ⟨hAnalytic31, h0, hχ⟩ := hWitness
      have hb : ∀ j, ‖thetaCoordinates3 M c₀ T v j‖ ≤ R := fun j =>
        (norm_le_pi_norm _ j).trans ((hR₀ _ hxK).trans (le_max_left _ _))
      have hθ : ‖thetaConstantAtLevel M (sym v)‖ ≤ R * ‖thetaConstantAtLevel M (sym v) c₀‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
        have := hb (some c)
        simp only [thetaCoordinates3, Option.elim, valueRatio, norm_div] at this
        rwa [div_le_iff₀ (norm_pos_iff.2 h0)] at this
      have hNormPowLe : ‖thetaConstantAtLevel M (sym v) c₀‖ ^ 4 ^ g ≤ R * ‖ratIndicator M T (sym v)‖ := by
        have := hb none
        simp only [thetaCoordinates3, Option.elim, norm_div, norm_pow] at this
        rwa [div_le_iff₀ (norm_pos_iff.2 hχ)] at this
      have hε : (R ^ (4 ^ g + 1))⁻¹ * ‖thetaConstantAtLevel M (sym v)‖ ^ 4 ^ g ≤ ‖ratIndicator M T (sym v)‖ := by
        rw [inv_mul_le_iff₀ (by positivity)]
        calc ‖thetaConstantAtLevel M (sym v)‖ ^ 4 ^ g ≤ (R * ‖thetaConstantAtLevel M (sym v) c₀‖) ^ 4 ^ g :=
              pow_le_pow_left₀ (norm_nonneg _) hθ _
          _ = R ^ 4 ^ g * ‖thetaConstantAtLevel M (sym v) c₀‖ ^ 4 ^ g := mul_pow _ _ _
          _ ≤ R ^ 4 ^ g * (R * ‖ratIndicator M T (sym v)‖) :=
              mul_le_mul_of_nonneg_left hNormPowLe (by positivity)
          _ = R ^ (4 ^ g + 1) * ‖ratIndicator M T (sym v)‖ := by ring
      obtain ⟨γ, hγ, τ', hTauMem6, hτ⟩ := hK₀ T hT (sym v) hAnalytic31 hε
      have hTauImageMem := hKCompact hTauMem6
      have hw : sym (upperTriangularCoords τ') = τ' := (hSum g).1 τ' hTauImageMem
      have hwH : upperTriangularCoords τ' ∈ heightSubmodule g := by
        show sym (upperTriangularCoords τ') ∈ siegelProof g
        rw [hw]
        exact hTauImageMem
      have hact : act5 γ (upperTriangularCoords τ') = v := by
        unfold act5
        rw [hw, ← hτ]
        exact ((hSum g).2.1 v).1
      refine ⟨γ⁻¹, inv_mem hγ, ?_⟩
      have hinv : act5 γ⁻¹ v = upperTriangularCoords τ' := by
        rw [← hact, ← ((hSum g).2.2.2 γ (upperTriangularCoords τ') hwH).2.2.2 γ⁻¹, inv_mul_cancel, (hSum g).2.2.1 _ hwH]
      rw [hinv]
      obtain ⟨s, hs, hScalarEq2⟩ := ((a2 g M 𝒯 hL).1 γ).1 hγ τ' hTauImageMem
      rw [← hτ] at hScalarEq2
      have hχs := ratIndicator_scale2 M T _ _ s hScalarEq2
      have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs
      refine ⟨⟨τ', hTauMem6, rfl⟩, ?_⟩
      simp only [F, Set.mem_preimage, Set.mem_Ici, le_inf_iff, sub_nonneg]
      rw [hw]
      rw [hScalarEq2, norm_smul, Pi.smul_apply, smul_eq_mul, norm_mul] at hθ
      rw [hScalarEq2, hχs, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_pow, hcard, mul_pow] at hNormPowLe
      constructor
      · refine le_of_mul_le_mul_left ?_ hs0
        calc ‖s‖ * ‖thetaConstantAtLevel M τ'‖ ≤ R * (‖s‖ * ‖thetaConstantAtLevel M τ' c₀‖) := hθ
          _ = ‖s‖ * (R * ‖thetaConstantAtLevel M τ' c₀‖) := by ring
      · refine le_of_mul_le_mul_left ?_ (pow_pos hs0 (4 ^ g))
        calc ‖s‖ ^ 4 ^ g * ‖thetaConstantAtLevel M τ' c₀‖ ^ 4 ^ g ≤ R * (‖s‖ ^ 4 ^ g * ‖ratIndicator M T τ'‖) := hNormPowLe
          _ = ‖s‖ ^ 4 ^ g * (R * ‖ratIndicator M T τ'‖) := by ring

end Siegel2.AnalyticUniformization
