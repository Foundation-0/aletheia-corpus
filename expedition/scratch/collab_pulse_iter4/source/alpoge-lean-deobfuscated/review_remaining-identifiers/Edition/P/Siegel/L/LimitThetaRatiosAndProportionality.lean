/- Reading edition
Shows that limits of theta ratios along the imaginary axis stay nonzero and proportional,
and that proportional theta value vectors arise from points related by a level congruence
element.
-/

import P.Siegel.T.ThetaCharacteristicsAndCuspLimits
set_option autoImplicit false

noncomputable section
namespace Siegel2.uniformHeightOrSubspace.R
open Matrix Complex Filter Topology
open Siegel2.AnalyticUniformization (Point3 sym upperTriangularCoords heightSubmodule ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5 imagPartMatrix)
open Siegel2.FrobeniusProjectiveFiltration (IC integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel diagonalEqualizer HasPermutationExpansion)
variable {g M m n : ℕ}

theorem reduction_chain_assembly (routing_lower_bound : GramDeterminantBounds) (zero_add_shift_eq_mixed_add_zero : growthProp) {𝒯 : Finset (Finset (LayeredIndex g M))} (lv : GradingRep g M 𝒯) {T : Finset (LayeredIndex g M)} (hT : T ∈ 𝒯)
    (hc : T.card = 4 ^ g) {c₀ : LayeredIndex g M} {β : ℂ → Point3 g} {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ᶠ t : ℝ in atTop, sym (β (t * I)) ∈ siegelProof g ∧ thetaConstantAtLevel M (sym (β (t * I))) c₀ ≠ 0 ∧
      (∀ c, ‖valueRatio M c₀ (sym (β (t * I))) c‖ ≤ B) ∧ ∃ x : ℂ, ‖x‖ ≤ B ∧ x * ∏ c ∈ T, valueRatio M c₀ (sym (β (t * I))) c = 1) :
    SourceCodeIndex β := by
  obtain ⟨c, C, -, H⟩ := zero_add_shift_eq_mixed_add_zero g M 𝒯 lv
  have hp : 1 ≤ B ^ 4 ^ g * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hB
  refine ⟨C * (1 + Real.log (B ^ 4 ^ g * B)), (h.mono fun t ⟨h1, h2, h3, x, h4, h5⟩ => ?_).frequently⟩
  obtain ⟨γ, -, -, e⟩ := H _ h1 T hT _ (Real.log_nonneg hp) (by
    generalize sym (β (t * I)) = τ at *
    have a1 : ‖thetaConstantAtLevel M τ‖ ≤ B * ‖thetaConstantAtLevel M τ c₀‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => by
      have := h3 c
      rwa [valueRatio, norm_div, div_le_iff₀ (norm_pos_iff.2 h2)] at this
    have a2 : ‖thetaConstantAtLevel M τ c₀‖ ^ 4 ^ g ≤ B * ‖ratIndicator M T τ‖ := by
      simp only [valueRatio, Finset.prod_div_distrib, Finset.prod_const, hc] at h5
      rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ h2)] at h5
      rw [← norm_pow, ← h5, norm_mul]; exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_mul_le_iff₀ (by positivity), mul_assoc]
    refine (pow_le_pow_left₀ (norm_nonneg _) a1 _).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left a2 (by positivity))
  refine ⟨γ, fun i j => ?_⟩
  rw [imagPartMatrix, act5, sym_of_isSymm (GaloisActionOnDomainPoints.integral_action_preserves_siegel routing_lower_bound γ h1).1.1]; exact e i j
theorem limit_theta_nonzero_and_ratio (canonical_height_bound_proof : jacobianIdentity) {𝒯 : Finset (Finset (LayeredIndex g M))} {c' : ℝ} (hBase46 : Base g M c' 𝒯) {c₀ : LayeredIndex g M}
    {β : ℂ → Point3 g} {b : Point3 g} (hb : HasTaggedMatrixLimit β b) {x : ℝ → LayeredIndex g M → ℂ} {a : LayeredIndex g M → ℂ}
    (hx : ∀ c, Tendsto (fun t => x t c) atTop (𝓝 (a c)))
    (h : ∀ᶠ t : ℝ in atTop, thetaConstantAtLevel M (sym (β (t * I))) c₀ ≠ 0 ∧ ∀ c, x t c = valueRatio M c₀ (sym (β (t * I))) c) :
    thetaConstantAtLevel M (sym b) c₀ ≠ 0 ∧ ∀ c, thetaConstantAtLevel M (sym b) c = thetaConstantAtLevel M (sym b) c₀ * a c := by
  have h1 : ∀ c, thetaConstantAtLevel M (sym b) c = thetaConstantAtLevel M (sym b) c₀ * a c := fun c =>
    tendsto_nhds_unique_of_eventuallyEq (tendsto_theta_along_imag canonical_height_bound_proof hb _) ((tendsto_theta_along_imag canonical_height_bound_proof hb _).mul (hx c)) (h.mono fun t ht => by
      change thetaConstantAtLevel M _ c = thetaConstantAtLevel M _ c₀ * x t c
      rw [ht.2, valueRatio, mul_div_cancel₀ _ ht.1])
  refine ⟨fun h0 => ?_, h1⟩
  obtain ⟨T, hT, e⟩ := hBase46.ratIndicator _ hb.1
  obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hBase46.card T hT]; positivity)
  exact Finset.prod_ne_zero_iff.1 e i hi (by rw [h1, h0, zero_mul])
theorem exists_level_element_of_proportional (routing_lower_bound : GramDeterminantBounds) {𝒯 : Finset (Finset (LayeredIndex g M))} {c' : ℝ} (hBase46 : Base g M c' 𝒯) {τ τ' : CoordinateFamily g}
    (h : τ ∈ siegelProof g) (h' : τ' ∈ siegelProof g) (e : NonzeroScalarProportional (thetaConstantAtLevel M τ) (thetaConstantAtLevel M τ')) :
    ∃ κ ∈ diagonal_equalizer_stable g M, CongruentMod (2 * M) κ.1 1 ∧ τ' = act2 κ.1 τ := by
  obtain ⟨γ, hγ, e⟩ := hBase46.sep _ h _ h' e
  rcases hBase46.hLiftCongr γ hγ with c | c
  · exact ⟨γ, hγ, c, e⟩
  let ε : SubFamily g := ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩
  have q : intToRat ε.1 = -1 := by ext i j; simp [ε, intToRat, one_apply]
  have a : ∀ x, rationalSymplecticAction (intToRat ε.1) x = x := fun x => by rw [q]; exact ((routing_lower_bound g).2.2.1 x).2
  refine ⟨γ * ε, mul_mem hγ (Subgroup.subset_closure fun x _ => ⟨1, one_ne_zero, by rw [(routing_lower_bound g).1, a, one_smul]⟩),
    GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.2 ?_, ?_⟩
  · rw [Submonoid.coe_mul, map_mul, GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.1 c, ← map_mul]; simp [ε]
  · rw [e, (routing_lower_bound g).1, (routing_lower_bound g).1, Submonoid.coe_mul, GaloisActionOnDomainPoints.rat_matrix_mul,
      (((routing_lower_bound g).2.2.2 _ ((routing_lower_bound g).2.1 ε).1).2 τ h).2.2 _ ((routing_lower_bound g).2.1 γ).1, a]

theorem ultralimitFiltration (routing_lower_bound : GramDeterminantBounds) (H : AdaptedProfileScheme) (canonical_height_bound_proof : jacobianIdentity) (zero_add_shift_eq_mixed_add_zero : growthProp) (pu : AlgebraicFunctionHasExpOrder) (monoElt : ModularDerivationStatement) : TaggedLimitProperty := by
  intro g M m n lv L _ _ _ I c₀ t τ τ' S X Z T ξ ev N Y J 𝒮 Γ ρ r y k β hBeta R D C P i ⟨s, hs, hz⟩
  have hξ : ∀ i, ξ i ∈ integralClosureSubring T := fun i => mem_closure_of_nat_mul_mem D.mod.pos (D.mod.hs i).1
  choose a ha using fun j => exists_limit_along_imag_axis pu ((monoElt g M m n lv L I c₀ T ξ Y J 𝒮 Γ ρ r y _ D.mod.basis hξ C (P.monoElt i)).1 j)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (tendsto_zero_of_pos_growth hz hs)
  have pt : ∀ᶠ x : ℝ in atTop, FieldInequalityAt I c₀ (zilber_pink_main (β i (x * Complex.I))) (symTrueBlock (β i (x * Complex.I))) (β i (x * Complex.I)).2 ∧
      Is I X (β i (x * Complex.I)).2 t := (tendsto_mul_I.eventually eventually_mem_upperHalfPlane_comap_im).mono fun x hx => by
    obtain ⟨a1, φ, -, a2⟩ := C.periodPoints2 _ ((P.monoElt i).2 _ hx)
    exact ⟨a1, (funext a2 : (β i (x * Complex.I)).2 = _) ▸ isTagged_map φ hξ D.ty⟩
  obtain ⟨hLv, ⟨𝒯, hT2, hq⟩, -⟩ := lv
  have ⟨hM, h4, _, c', _, _, _, _, _, _, hBase46⟩ := hT2
  have r1 : ∀ b, HasTaggedMatrixLimit (fun u => blockComponent3 false (β i u).1) b → _ := fun b hb =>
    limit_theta_nonzero_and_ratio canonical_height_bound_proof hBase46 hb (fun c => ha (I.u c)) (pt.mono fun x hx => ⟨hx.1.2.2.1, fun c => (hx.1.2.2.2.2.2 c).1⟩)
  rcases t with ⟨T₀, c₁⟩ | ⟨Z₀, o, c₁⟩
  · refine ⟨fun _ => ?_, by simp⟩
    have hEventBound : ∀ᶠ x : ℝ in atTop, ∀ j, ‖(β i (x * Complex.I)).2 j‖ ≤ ‖a‖ + 1 :=
      (((tendsto_pi_nhds.2 ha).norm).eventually_le_const (lt_add_one ‖a‖)).mono fun x hx j =>
        (norm_le_pi_norm _ j).trans hx
    have hB : 1 ≤ ‖a‖ + 1 := le_add_of_nonneg_left (norm_nonneg _)
    obtain ⟨b, hb⟩ := P.lim i false (P.nonvanishing_short_word i false (reduction_chain_assembly routing_lower_bound zero_add_shift_eq_mixed_add_zero hT2 ((hq _).2 D.ty.1) D.ty.1.1 hB
      ((pt.and hEventBound).mono fun x ⟨⟨⟨p1, _, p2, _, _, hStep16⟩, q⟩, w⟩ => ⟨p1, p2, fun c => (hStep16 c).1 ▸ w _, _, w _,
        (congrArg _ (Finset.prod_congr rfl fun c _ => (hStep16 c).1.symm)).trans q.2.1⟩)))
    obtain ⟨b', hb'⟩ := P.lim i true (P.nonvanishing_short_word i true (reduction_chain_assembly routing_lower_bound zero_add_shift_eq_mixed_add_zero hT2 ((hq _).2 D.ty.1) D.ty.1.1 hB
      ((pt.and hEventBound).mono fun x ⟨⟨⟨_, p1, _, p2, _, hStep16⟩, q⟩, w⟩ => ⟨p1, p2, fun c => (hStep16 c).2 ▸ w _, _, w _,
        (congrArg _ (Finset.prod_congr rfl fun c _ => (hStep16 c).2.symm)).trans q.2.2.1⟩)))
    obtain ⟨e1, e2⟩ := r1 b hb
    obtain ⟨f1, f2⟩ := limit_theta_nonzero_and_ratio canonical_height_bound_proof hBase46 hb' (fun c => ha (I.u' c))
      (pt.mono fun x hx => ⟨hx.1.2.2.2.1, fun c => (hx.1.2.2.2.2.2 c).2⟩)
    have hEqOnPairs : ∀ c, a (I.u c) = a (I.u' c) := fun c => by
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).sub (ha (I.u' c))) ((ha I.z).mul (ha (I.ρ c)))
        (pt.mono fun x hx => hx.2.2.2.2.2 c)
      rwa [z0, zero_mul, sub_eq_zero] at this
    obtain ⟨κ, hAdjoint, hKAddTwo, hLower⟩ := exists_level_element_of_proportional routing_lower_bound hBase46 hb.1 hb'.1 ⟨_, div_ne_zero f1 e1, funext fun c => by
      rw [Pi.smul_apply, smul_eq_mul, e2 c, f2 c, hEqOnPairs, ← mul_assoc, div_mul_cancel₀ _ e1]⟩
    refine ⟨κ, hAdjoint, GaloisActionOnDomainPoints.sameValueAt.of_dvd3 hKAddTwo (Nat.mul_dvd_mul_left 2 hLv), b, e1, hb, ?_⟩
    rwa [act5, ← hLower, chart_sym]
  · refine ⟨by simp, fun _ h1 => ?_⟩
    obtain ⟨b, hb⟩ := P.lim i false h1
    obtain ⟨-, hTy, -, -, -, -, -, -, b₀, hb₀⟩ := D.ty
    obtain ⟨S₁, nz⟩ := theta_scheme_of_siegel H one_pos hb.1
    obtain ⟨w, hw⟩ := nz b₀
    obtain ⟨c, b₁, k, e, hc⟩ := exists_char_decomposition hM h4 (b₀ + (2 * ((1 : ℕ) : ℤ)) • w)
    obtain ⟨j, hj⟩ := scheme_shift_by_four S₁ b₁ k
    have e0 : a (I.u c) = 0 := by
      by_cases hDataZ : c ∈ Z₀
      · exact tendsto_nhds_unique_of_eventuallyEq (ha _) tendsto_const_nhds
          (pt.mono fun x hx => hx.2.2.2.2.2.2.1 c hDataZ)
      have h0 := (hb₀ c fun x => ⟨w x - 2 * k x, by
        have := congrFun e x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_one] at this
        linear_combination hc x - M * this⟩).resolve_left hDataZ
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).pow (o c₁)) (((ha I.z).pow (o c)).mul (ha (I.ρ c)))
        (pt.mono fun x hx => (hx.2.2.2.2.2.2.2.1 c hDataZ).1)
      rwa [z0, zero_pow h0.ne', zero_mul, pow_eq_zero_iff hTy.ne'] at this
    rw [theta_scaled_eq_char hM one_pos hc, (r1 b hb).2 c, e0, mul_zero, mul_zero, ← e] at hj
    exact hw (by simpa using hj)

end Siegel2.uniformHeightOrSubspace.R
