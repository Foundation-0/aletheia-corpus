/- Reading edition
Establishes explicit levels at which theta frames are nonvanishing and zero loci land in
the image, together with cost bounds, divisibility consequences and Galois action on theta
values.
-/

import P.Siegel.T.ThetaEmbeddingProjectivePropertiesPart2
import P.Siegel.T.ThetaIdealAndGaloisConjugation
import P.SpecialSubvarieties.S.ShiftedGaussianLatticeSumBounds
import P.AbelianHeights.E.ExplicitThetaConstantAndProductBoundsPart2
import P.AbelianHeights.T.ThetaConstantImageZariskiClosurePart2
import P.AbelianHeights.E.ExplicitLevelThetaConeClosurePart2
import P.AbelianHeights.T.ThetaSymplecticTransformationAssembly
import P.AbelianHeights.T.ThetaFrameMinorAtPrescribedLevelPart2
import P.AbelianHeights.C.CongruenceLevelBoundAssemblyPart2
import P.AbelianHeights.R.ReducedThetaConstantEstimatesPart2
import P.AbelianHeights.E.ExplicitThetaCongruenceLevelPart3

set_option autoImplicit false

noncomputable section
namespace Siegel2.N
open Siegel2.Relations2 ArithmeticCore.AbelianHeights2 Matrix Complex MvPolynomial

theorem frame_nonvanishing_level : FaltingsHeightBounds.FrameNonvanishingLevel fun g => 2 * gaussianMomentCost g (reduce2 g) := by
  have h := congruence_level_bound_assembly _
    (fun g c => max (FaltingsHeightBounds.frameThreshold g c) (gaussianMomentCost g (reduce2 g))) symplectic_action_well_defined siegel_reduction_constant_holds
    (fun g c hc M hM => theta_frame_bound_at_threshold g c hc M ((le_max_left _ _).trans hM))
    (frame_nonvanishing_invariance_proof symplectic_action_well_defined theta_symplectic_transformation
      thetaConstant_contDiff_perturbation)
  convert h using 3 with g
  rw [max_eq_right (show _ ≤ gaussianMomentCost g (reduce2 g) from GaussianLatticeBounds.bound_inv_le g (siegelConstant_pos g)), max_eq_left (Nat.succ_pos _)]

theorem zeroLocus_nonvanishing_level : FaltingsHeightBounds.ZeroLocusNonvanishingLevel galoisThetaLevel := by
  have h := theta_cone_closure_explicit_level _ (fun g c => max (FaltingsHeightBounds.decayThreshold g c) (gaussianSumCost g (reduce2 g)))
    symplectic_action_well_defined siegel_reduction_constant_holds theta_symplectic_transformation thetaConstant_contDiff_perturbation
    fun g c hc M hM => theta_constant_bounds_at_threshold g c hc M ((le_max_left _ _).trans hM)
  have h' : FaltingsHeightBounds.ClosureNonvanishingLevel fun g => 2 * gaussianSumCost g (reduce2 g) := by
    convert h using 3 with g
    rw [max_eq_right (show _ ≤ gaussianSumCost g (reduce2 g) from GaussianLatticeBounds.reciprocal_scale_le_gaussian_sum_cost g (siegelConstant_pos g)), max_eq_left (Nat.succ_pos _)]
  exact theta_image_product_bound_assembly _ _ (theta_ideal_property_of_regularity thetaConstant_contDiff_perturbation)
    (step_aux_of_reduction symplectic_action_well_defined exists_uniform_siegel_reduction) frame_nonvanishing_level thetaConstant_contDiff_perturbation h'
    primitive_element_presentation generic_locus_dense
    (separable_cover_component_polynomial nonvanishing_locus_connected polynomial_of_linewise_growth)
    immersion_image_open_in_zero_locus

theorem cost_bound_of_level (g M n : ℕ) (hn : 0 < n) (hM : gaussianSumCost g n ≤ M) : ThetaConstantNormBounds g M n := by
  haveI : NeZero M := ⟨by unfold gaussianSumCost at hM; omega⟩
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hOneLePow : (1 : ℝ) ≤ (6 * (n : ℝ) ^ 2) ^ g := one_le_pow₀ (by nlinarith)
  rintro τ ⟨hτ, r1, r2, hImageEq, hTauSpec⟩
  obtain ⟨⟨c', k1_2⟩, k2, hLower8⟩ := theta_bounds_of_gaussian_sum_bound g (1 / n) (by positivity) M ((GaussianLatticeBounds.reciprocal_scale_le_gaussian_sum_cost g hn).trans hM) _ hOneLePow
    (fun c => tsum_le_of_sum_le' (by positivity) (GaussianLatticeBounds.shifted_gaussian_sum_le_six_pow hn
      (by have : 0 ≤ Real.pi * (1 / (n : ℝ)) ^ 2 := by positivity
          linarith)
      (fun i => by positivity) fun i => (div_le_one hM').2 (Nat.cast_le.2 (c.1 i).2.le))) τ
    ⟨r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hτ.1.apply i j] at this), hImageEq, hTauSpec⟩
  have e : (exists_scaled_trace_projection g n : ℝ) = ((6 * (n : ℝ) ^ 2) ^ g) ^ 4 ^ g + 32 * n := by rw [exists_scaled_trace_projection, ← pow_mul]; push_cast; rfl
  have h7 := le_self_pow₀ hOneLePow (by positivity : 4 ^ g ≠ 0)
  have hδ : 1 / (exists_scaled_trace_projection g n : ℝ) ≤ min (1 / 2) (Real.pi * (1 / n) / 32) := by
    refine (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 32 * n) (by linarith)).trans
      (le_min (one_div_le_one_div_of_le two_pos (by linarith)) ?_)
    rw [show Real.pi * (1 / (n : ℝ)) / 32 = Real.pi / (32 * n) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) (by positivity)
  refine ⟨⟨selectCoordinateBlock.symm c', hδ.trans ?_⟩, fun i => ?_, fun T hT => ?_⟩
  · rwa [theta_eq_phase_mul_constant, norm_mul, norm_phase_eq_one2, one_mul, Equiv.apply_symm_apply]
  · rw [theta_eq_phase_mul_constant, norm_mul, norm_phase_eq_one2, one_mul]; linarith [k2 (selectCoordinateBlock i)]
  · rw [prod_eq, norm_mul, norm_prod, Finset.prod_eq_one fun i _ => norm_phase_eq_one2 i, one_mul, rescale_theta_eq_constant]
    refine (hLower8 _ ((frame_set_iff_map T).1 (mem_halfCharacteristicSets.1 hT))).trans ?_
    rw [Finset.card_map, card_frame_set_eq (mem_halfCharacteristicSets.1 hT)]
    have hSumImNonneg : 0 ≤ ∑ i, (τ i i).im := Finset.sum_nonneg fun i _ => le_trans (by positivity) (r1 i)
    exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hδ hSumImNonneg)))
      (Real.exp_pos _).le (Nat.cast_nonneg _)

theorem level_divisibility_consequences : ThetaBaseLevelProperty := by
  intro g n M hn hM hd
  haveI : NeZero M := ⟨hM.ne'⟩
  have hDvdM : galoisThetaLevel g ∣ M := ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans hd
  have hFourDvd2 : 4 ∣ M := dvd_trans ⟨gaussianMomentCost g (reduce2 g) * gaussianSumCost g (reduce2 g), by rw [galoisThetaLevel]; ring⟩ hDvdM
  have d2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hFourDvd2
  have h₁ := cost_bound_of_level g M n hn (Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd))
  have h₂ := (zeroLocus_nonvanishing_level g).2 M hM hDvdM
  have h₃ := exists_congruence_symplectic_of_level g M hM (((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans hd)
  have h₄ := (theta_congruence_level_two_mul g 2 le_rfl).2 M hM hFourDvd2 d2
  have h₅ := (frame_nonvanishing_level g).2 M hM ((dvd_mul_right _ _).trans hDvdM)
  refine ⟨hFourDvd2, ⟨theta_value_differentiable_on, fun T hT => card_frame_set_eq (mem_halfCharacteristicSets.1 hT), theta_transformation_law d2, exists_frame_prod_ne_zero hFourDvd2,
    ⟨_, _, one_div_pos.2 (Nat.cast_pos.2 (by unfold exists_scaled_trace_projection; positivity)), h₁⟩, ?_, ?_, ?_, direction_eq_zero_of_deriv_proportional h₅⟩, h₁⟩
  · rintro x ⟨T, hT, hx⟩ hP
    obtain ⟨τ, hτ, s, e⟩ := h₂ (toScaledCoord x) (fun P hHomogeneous => by
        show eval (toScaledCoord x) P = 0
        rw [← sum_homogeneousComponent P, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        obtain ⟨Q, hQ, hQHomog⟩ := ConeMap.isForm_comp_linear (homogeneousComponent_isHomogeneous k P) (toScaledCoord (g := g) (M := M))
        refine (hQHomog x).trans (hP k Q hQ fun τ hτ => (hQHomog _).symm.trans ?_)
        show eval (toScaledCoord (thetaConstantAtLevel M τ)) _ = 0
        rw [rescale_theta_eq_constant]
        exact eval_homogeneous_component_eq_zero P _ (fun s => hHomogeneous _ ⟨τ, hτ, s, rfl⟩) k)
      ⟨_, (frame_set_iff_map T).1 (mem_halfCharacteristicSets.1 hT), fun h0 => hx (by rw [prod_eq, h0, mul_zero])⟩
    have e' : x = s • thetaConstantAtLevel M τ := rescale_injective (by rw [map_smul, rescale_theta_eq_constant]; exact e)
    refine ⟨τ, hτ, s, fun h0 => hx ?_, e'⟩
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [card_frame_set_eq (mem_halfCharacteristicSets.1 hT)]; positivity)
    exact Finset.prod_eq_zero hi (by rw [e', h0, zero_smul, Pi.zero_apply])
  · intro τ hτ τ' hτ' hp
    obtain ⟨κ, hκ, hKappaEq⟩ := (orthogonal_iff_proportional_thetaConstant τ τ').1 hp
    obtain ⟨γ, hγ, hcg, e⟩ := h₃ τ τ' hτ hτ' ⟨κ, hκ, hKappaEq⟩
    refine ⟨⟨γ, hγ⟩, Subgroup.subset_closure fun σ hσ => (orthogonal_iff_proportional_thetaConstant _ _).2 ?_, e⟩
    obtain ⟨ε, hε, ht⟩ := h₄ γ hγ hcg
    obtain ⟨A, h, h0, e1⟩ := ht τ hτ
    obtain ⟨A', h', hNeZero, e2⟩ := ht σ hσ
    refine ⟨h' 0 * (κ / h 0), mul_ne_zero (hNeZero 0) (div_ne_zero hκ (h0 0)), funext fun c => ?_⟩
    obtain ⟨c', hc', hn⟩ := even_level_theta_class_nonvanishing ThetaNonvanishing3.theta_values_not_all_zero g M τ c hM d2 hτ
    have k1_2 := e1 0 c'
    have k2 := e2 0 c
    rw [mulVec_zero] at k1_2 k2
    have hLower8 : κ * thetaConstant M τ c' = h 0 * ε c' * thetaConstant M τ c' := by
      rw [← e] at k1_2
      exact (congrFun hKappaEq c').symm.trans k1_2
    have hEpsEq : ε c = κ / h 0 := by
      rw [hε c c' hc', mul_right_cancel₀ hn hLower8, mul_div_cancel_left₀ _ (h0 0)]
    rw [hEpsEq] at k2
    exact k2
  · intro γ hγ
    obtain ⟨τ, hτ, hTauEq⟩ := exists_siegel_point_stabilizer_pm_one g
    obtain ⟨δ, hδ, hcg, e⟩ := h₃ τ (act2 γ.1 τ) hτ (symplectic_action_well_defined2 g _ _ γ.2 hτ).2
      ((orthogonal_iff_proportional_thetaConstant _ _).1 (theta_related_of_mem_level hγ τ hτ))
    let d : SubFamily g := ⟨δ, hδ⟩
    have hM' := siegel_action_properties2 g
    have hfix : siegelAction (d⁻¹ * γ).1 τ = τ := by
      rw [show siegelAction (d⁻¹ * γ).1 τ = siegelAction d⁻¹.1 (act2 γ.1 τ) from (hM' _ _ _ d⁻¹.2 γ.2 hτ).1, e,
        ← show siegelAction (d⁻¹ * d).1 τ = siegelAction d⁻¹.1 (siegelAction δ τ) from (hM' _ _ _ d⁻¹.2 hδ hτ).1,
        inv_mul_cancel]
      exact identity_acts_trivially g τ
    have hGammaEq : γ.1 = δ * (d⁻¹ * γ).1 := congrArg Subtype.val (mul_inv_cancel_left d γ).symm
    rw [mul_comm M 2] at hcg
    rcases hTauEq _ (d⁻¹ * γ).2 hfix with h1 | h1
    · left; rw [hGammaEq, h1, mul_one]; exact hcg
    · right; rw [hGammaEq, h1]
      intro i j
      have : δ * -1 - -1 = -(δ - 1) := by simp only [mul_neg, mul_one, neg_sub]; abel
      rw [this, Matrix.neg_apply]
      exact (hcg i j).neg_right

theorem galois_action_on_theta_values : GaloisThetaTwistProperty := by
  intro g L hL hd σ k hk τ hτ
  have hFourDvd2 : 4 ∣ L := dvd_trans ⟨gaussianMomentCost g (reduce2 g) * gaussianSumCost g (reduce2 g), by rw [galoisThetaLevel]; ring⟩ hd
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  obtain ⟨⟨k', hk'⟩, t, hKDecomp⟩ := int_eq_fin_add_mul (L := 2 * L ^ 2) (by positivity) k
  have hCastKDecomp : (k : ℂ) = k' + 2 * L ^ 2 * t := by exact_mod_cast hKDecomp
  have hσ : ∀ n : ℤ, σ (ex (n / (2 * L ^ 2))) = ex (n * k / (2 * L ^ 2)) := by
    intro n
    rw [div_eq_mul_one_div, ex_int_mul2, map_zpow₀, hk, ← ex_int_mul2, mul_div_assoc]
  have hSigmaValue : σ (rootOfUnityLevelSq L 1) = rootOfUnityLevelSq L k' := by
    have e1 : rootOfUnityLevelSq L 1 = ex ((2 : ℤ) / (2 * L ^ 2)) := by
      rw [rootOfUnityLevelSq, ex]; congr 1; push_cast; field_simp
    rw [e1, hσ, rootOfUnityLevelSq, ex, exp_eq_exp_iff_exists_int]
    refine ⟨2 * t, ?_⟩
    rw [hCastKDecomp]; push_cast; field_simp
  have hcop : Nat.Coprime k' L := by
    have hp : IsPrimitiveRoot (rootOfUnityLevelSq L 1) (L ^ 2) := by
      have := Complex.isPrimitiveRoot_exp (L ^ 2) (by positivity)
      simpa [rootOfUnityLevelSq] using this
    have hq := hp.map_of_injective (f := σ) σ.injective
    have e : rootOfUnityLevelSq L k' = rootOfUnityLevelSq L 1 ^ k' := by
      rw [rootOfUnityLevelSq, rootOfUnityLevelSq, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [hSigmaValue, e] at hq
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self L two_ne_zero)
      ((hp.pow_iff_coprime (by positivity) k').1 hq)
  obtain ⟨w, hw⟩ := characteristic_scaling_equiv g L hL k' hcop
  have hε : ∀ c : ThetaCharacteristic g L, galoisTwistPhase L k' c ≠ 0 := fun c => exp_ne_zero _
  obtain ⟨T, hT, hχ⟩ := exists_nonvanishing_theta_subset g L hL hFourDvd2 τ hτ
  have hχ' : ∀ c ∈ T, thetaConstant L τ c ≠ 0 := by
    rw [characteristicMonomial, map_prod, Finset.prod_ne_zero_iff] at hχ
    exact fun c hc => by simpa [thetaConstantVector] using hχ c hc
  obtain ⟨τ', hτ', s, e⟩ := (zeroLocus_nonvanishing_level g).2 L hL hd
    (fun c => σ (thetaConstant L τ (w.symm c)) / galoisTwistPhase L k' (w.symm c))
    (fun P hP => by
      have := theta_ideal_description g L hL σ k' hcop hSigmaValue w hw τ hτ 0 (rename Sum.inl P) (by
        rintro _ ⟨ρ, hρ, z, s, r, rfl⟩
        have := hP _ ⟨ρ, hρ, s, rfl⟩
        rw [aeval_rename]
        exact this)
      rw [eval_rename] at this
      exact this)
    ⟨_, scaling_preserves_char_set_property g L hL k' hFourDvd2 hcop w hw T hT, by
      rw [characteristicMonomial, map_prod, Finset.prod_map, Finset.prod_ne_zero_iff]
      intro c hc
      simpa [hε] using hχ' c hc⟩
  have e' : ∀ c, σ (thetaConstant L τ c) = galoisTwistPhase L k' c * (s * thetaConstant L τ' (w c)) := by
    intro c
    have := congrFun e (w c)
    simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, thetaConstantVector] at this
    rw [← this, mul_div_cancel₀ _ (hε c)]
  refine ⟨τ', hτ', s, fun h0 => ?_, fun y => ?_⟩
  · obtain ⟨c, hc, -⟩ := hT.2.2.2 (show ((0, 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈ _ from fun j => by simp)
    have := e' c
    rw [h0, zero_mul, mul_zero, map_eq_zero] at this
    exact hχ' c hc this
  · choose a p hp using fun j => int_eq_fin_add_mul hL (-y (.inr j))
    choose b q hq using fun j => int_eq_fin_add_mul hL (y (.inl j))
    have hp' : ∀ j, -(y (.inr j) : ℂ) = (a j : ℕ) + L * p j := fun j => by exact_mod_cast hp j
    have hq' : ∀ j, (y (.inl j) : ℂ) = (b j : ℕ) + L * q j := fun j => by exact_mod_cast hq j
    have hLeftBlockMulVec : ∀ j, ((fromBlocks (k • 1) 0 0 1 : MatrixFamily g ℤ) *ᵥ y) (.inl j) = k * y (.inl j) := by
      intro j; simp [fromBlocks_mulVec, smul_mulVec]
    have yr : ∀ j, ((fromBlocks (k • 1) 0 0 1 : MatrixFamily g ℤ) *ᵥ y) (.inr j) = y (.inr j) := by
      intro j; simp [fromBlocks_mulVec]
    have hdm : ∀ j, ((k' * (b j : ℕ) % L : ℕ) : ℂ) + L * ((k' * (b j : ℕ) / L : ℕ) : ℂ) = k' * (b j : ℕ) :=
      fun j => by exact_mod_cast Nat.mod_add_div (k' * (b j : ℕ)) L
    rw [characteristic_theta_eq_ex_mul_thetaConstant τ _ (a, b) p q (fun j => by push_cast; field_simp; linear_combination hp' j)
        (fun j => by push_cast; field_simp; linear_combination hq' j),
      characteristic_theta_eq_ex_mul_thetaConstant τ' _ (w (a, b)) p (fun j => ((k' * (b j : ℕ) / L : ℕ) : ℤ) + 2 * L * t * (b j : ℕ) + k * q j)
        (fun j => by
          rw [hw, yr]; show _ = ((a j : ℕ) : ℂ) / L + _
          push_cast; field_simp; linear_combination hp' j)
        (fun j => by
          rw [hw, hLeftBlockMulVec]; show _ = ((k' * (b j : ℕ) % L : ℕ) : ℂ) / L + _
          have := hdm j
          generalize (k' * (b j : ℕ) % L : ℕ) = u at this ⊢
          generalize (k' * (b j : ℕ) / L : ℕ) = v at this ⊢
          push_cast; field_simp
          linear_combination (k : ℂ) * hq' j - this + ((b j : ℕ) : ℂ) * hCastKDecomp),
      map_mul, e']
    have e1 : ∑ j, (((((y (.inr j) : ℚ) / L : ℚ)) : ℂ) * ((((y (.inl j) : ℚ) / L : ℚ)) : ℂ) / 2 +
        ((a j : ℕ) : ℂ) / L * q j) =
        ((∑ j, (y (.inr j) * y (.inl j) + 2 * L * (a j : ℕ) * q j) : ℤ) : ℂ) / (2 * L ^ 2) := by
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    rw [e1, hσ, ← mul_assoc, mul_left_comm]
    congr 2
    rw [galoisTwistPhase, ex, ex, ← exp_add, exp_eq_exp_iff_exists_int]
    refine ⟨-∑ j, 2 * t * (a j : ℕ) * (b j : ℕ), ?_⟩
    simp only [hLeftBlockMulVec, yr, hw, scaleCharacteristic]
    rw [← mul_add, mul_comm _ (2 * (Real.pi : ℂ) * I), ← mul_add]
    congr 1
    rw [Int.cast_neg, Int.cast_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize (k' * (b j : ℕ) / L : ℕ) = v
    push_cast; field_simp; ring

end Siegel2.N
