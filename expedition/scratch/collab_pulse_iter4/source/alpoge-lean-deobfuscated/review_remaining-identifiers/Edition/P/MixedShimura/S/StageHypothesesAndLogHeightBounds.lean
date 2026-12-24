/- Reading edition
Defines norm-ratio stage hypotheses on coordinate vectors, shows they survive scaling,
compact families and low-fixing actions, and bounds heights by C·log Y to assemble the
stage bound statement.
-/

import P.MixedShimura.P.ProportionalCoordinatesAndStabilizers

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.B
open Matrix Complex Siegel2 Filter Topology

variable {g r M : ℕ}

theorem norm_eq_of_perm_scaled {ι : Type} [Fintype ι] (e : ι ≃ ι) {x y : ι → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, ‖y (e i)‖ = a * ‖x i‖) : ‖y‖ = a * ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) ?_
  · rw [← e.apply_symm_apply i, h]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x _) ha
  · rw [← Real.norm_of_nonneg ha, ← norm_smul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha, ← h]
    exact norm_le_pi_norm y _

theorem half_le_log_of_two_le {Y : ℝ} (hY : 2 ≤ Y) : 1 / 2 ≤ Real.log Y := by
  linarith [Real.log_le_log two_pos hY, Real.log_two_gt_d9]

theorem le_log_bound_of_exp_decay {a b Y t : ℝ} (ha : 0 < a) (hb : 0 < b) (hY : 2 ≤ Y) (h : a ≤ Y * (b * Real.exp (-t))) :
    t ≤ (1 + 2 * |Real.log b - Real.log a|) * Real.log Y := by
  have h1 := Real.log_le_log ha h
  rw [Real.log_mul (by linarith) (by positivity), Real.log_mul hb.ne' (Real.exp_ne_zero _), Real.log_exp] at h1
  nlinarith [le_abs_self (Real.log b - Real.log a),
    mul_le_mul_of_nonneg_left (half_le_log_of_two_le hY) (abs_nonneg (Real.log b - Real.log a))]

def HasCoordinateNormBounds (𝒯 : Finset (Finset (LayeredIndex g M))) (Y : ℝ) (x : PreservesUpper g r M → ℂ) : Prop :=
  (∃ U ∈ 𝒯, ‖x‖ ^ 4 ^ g ≤ Y * ‖∏ c ∈ U, x (none, c)‖) ∧ ∀ o, ‖x‖ ≤ Y * ‖fun c => x (o, c)‖

variable {c₀ Y : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))}

theorem coordinate_norm_bounds_of_scaling {x y : PreservesUpper g r M → ℂ} {a : ℝ} (ha : 0 ≤ a) (h1 : ‖y‖ = a * ‖x‖)
    (h2 : ∀ o, ‖fun c => y (o, c)‖ = a * ‖fun c => x (o, c)‖)
    (h3 : ∀ U ∈ 𝒯, ∃ U' ∈ 𝒯, ‖∏ c ∈ U', y (none, c)‖ = a ^ 4 ^ g * ‖∏ c ∈ U, x (none, c)‖) (h : HasCoordinateNormBounds 𝒯 Y x) :
    HasCoordinateNormBounds 𝒯 Y y := by
  obtain ⟨⟨U, hU, k1_2⟩, k2⟩ := h
  obtain ⟨U', hU', e⟩ := h3 U hU
  refine ⟨⟨U', hU', ?_⟩, fun o => ?_⟩
  · rw [h1, e, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left k1_2 (by positivity)
  · rw [h1, h2, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (k2 o) ha

theorem stageHyp_smul (hc : ∀ U ∈ 𝒯, U.card = 4 ^ g) (s : ℂ) {x : PreservesUpper g r M → ℂ} (h : HasCoordinateNormBounds 𝒯 Y x) : HasCoordinateNormBounds 𝒯 Y (s • x) :=
  coordinate_norm_bounds_of_scaling (norm_nonneg s) (norm_smul _ _) (fun o => norm_smul s fun c => x (o, c)) (fun U hU => ⟨U, hU, by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hc U hU, norm_mul, norm_pow]⟩) h

theorem exists_stageHyp_on_compact {K : Set (PreservesUpper g r M → ℂ)} (hK : IsCompact K) (h : ∀ x ∈ K, IsAdapted 𝒯 x) :
    ∃ Y, 2 ≤ Y ∧ ∀ x ∈ K, HasCoordinateNormBounds 𝒯 Y x := by
  have mono : ∀ {Y Y' : ℝ} {x : PreservesUpper g r M → ℂ}, Y ≤ Y' → HasCoordinateNormBounds 𝒯 Y x → HasCoordinateNormBounds 𝒯 Y' x := fun l ⟨⟨U, hU, k1_2⟩, k2⟩ =>
    ⟨⟨U, hU, k1_2.trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩,
      fun o => (k2 o).trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩
  refine hK.induction_on (p := fun S => ∃ Y, 2 ≤ Y ∧ ∀ x ∈ S, HasCoordinateNormBounds 𝒯 Y x) ⟨2, le_rfl, fun _ h => h.elim⟩
    (fun S S' l ⟨Y, h1, h2⟩ => ⟨Y, h1, fun x hx => h2 x (l hx)⟩)
    (fun S S' ⟨Y, h1, h2⟩ ⟨Y', _, h2'⟩ => ⟨max Y Y', le_max_of_le_left h1, fun x hx =>
      hx.elim (fun hx => mono (le_max_left _ _) (h2 x hx)) fun hx => mono (le_max_right _ _) (h2' x hx)⟩)
    fun x hx => ?_
  obtain ⟨⟨U, hU, k1_2⟩, k2⟩ := h x hx
  have ev : ∀ a b : ℝ, 0 < b → ∀ᶠ Y : ℝ in atTop, a < Y * b := fun a b hb =>
    (tendsto_id.atTop_mul_const hb).eventually_gt_atTop a
  obtain ⟨Y, hYGeTwo, y2, hYEventually⟩ := ((eventually_ge_atTop (2 : ℝ)).and ((ev (‖x‖ ^ 4 ^ g) _ (norm_pos_iff.2 k1_2)).and
    (eventually_all.2 fun o => ev ‖x‖ ‖fun c => x (o, c)‖ (norm_pos_iff.2 (Function.ne_iff.2 (k2 o)))))).exists
  have e1 : ∀ᶠ y in 𝓝 x, ‖y‖ ^ 4 ^ g < Y * ‖∏ c ∈ U, y (none, c)‖ :=
    ContinuousAt.eventually_lt (continuous_norm.pow _).continuousAt
      (continuous_const.mul (continuous_finset_prod U fun c _ => continuous_apply (none, c)).norm).continuousAt y2
  have e2 : ∀ᶠ y in 𝓝 x, ∀ o, ‖y‖ < Y * ‖fun c => y (o, c)‖ := eventually_all.2 fun o =>
    ContinuousAt.eventually_lt continuous_norm.continuousAt
      (continuous_const.mul (continuous_pi fun c => continuous_apply (o, c)).norm).continuousAt (hYEventually o)
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (e1.and e2), Y, hYGeTwo, fun y hy => ⟨⟨U, hU, hy.1.le⟩, fun o => (hy.2 o).le⟩⟩

namespace ThetaTransformationHypotheses
variable (X : ThetaTransformationHypotheses)
include X

theorem stageHyp_of_fixesLow_action (hG : Good g M c₀ 𝒯) {γ : SubFamily (g + r)} (h : FixesLowVectors γ) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r)
    (hy : HasCoordinateNormBounds 𝒯 Y (co M T)) : HasCoordinateNormBounds 𝒯 Y (co M (act2 γ.1 T)) := by
  have hM := hG.grading_rep.1
  obtain ⟨e, he, H⟩ := X.mono (r := r) hG
  obtain ⟨π, ζ, z, -, H⟩ := H γ h
  obtain ⟨s, -, hsScale⟩ := H T hT
  have hk : ∀ k, ‖co M (act2 γ.1 T) (k.1, π k.1 k.2)‖ = ‖s‖ * ‖co M T k‖ := fun k => by
    rw [hsScale, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z k) he.ne', mul_one]
  have h2 : ∀ o, ‖fun c => co M (act2 γ.1 T) (o, c)‖ = ‖s‖ * ‖fun c => co M T (o, c)‖ := fun o =>
    norm_eq_of_perm_scaled (π o) (norm_nonneg _) fun c => hk (o, c)
  refine coordinate_norm_bounds_of_scaling (norm_nonneg s) (norm_eq_of_perm_scaled (Equiv.prodCongrRight π) (norm_nonneg _) hk) h2 (fun U hU => ?_) hy
  obtain ⟨-, γ₀, b, c, -, e'⟩ := (X.rho_inv_mul_rho g r).2.2.1 γ h
  obtain ⟨π', ζ', z', hU', H'⟩ := hG.base.mono γ₀
  obtain ⟨s', -, es'⟩ := H' (tau2 T) hT.2
  have hk' : ∀ i, ‖thetaConstantAtLevel M (act2 γ₀.1 (tau2 T)) (π' i)‖ = ‖s'‖ * ‖thetaConstantAtLevel M (tau2 T) i‖ := fun i => by
    rw [es', norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z' i) (by positivity), mul_one]
  have h3 := h2 none
  simp only [coord_none_eq_thetaNull (X.arithmeticAction_mem_of_terms h hT).1, coord_none_eq_thetaNull hT.1, (X.action_components_of_decomp h e' hT).1] at h3 ⊢
  have h4 : ‖s'‖ = ‖s‖ := mul_right_cancel₀ (norm_ne_zero_iff.2 ((X.a2 g M 𝒯 hG.grading_rep).2.2.2.1 (tau2 T) hT.2))
    ((norm_eq_of_perm_scaled π' (norm_nonneg _) hk').symm.trans h3)
  refine ⟨_, hU' U hU, ?_⟩
  simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, hk', Finset.prod_mul_distrib, Finset.prod_const,
    hG.base.card U hU, h4]

theorem exists_log_height_bound (hG : Good g M c₀ 𝒯) : ∃ C : ℝ, ∀ T ∈ siegelBlockMatrices g r, IsReduced3 c₀ (tau2 T) → ∀ Y, 2 ≤ Y →
    HasCoordinateNormBounds 𝒯 Y (co M T) → imaginaryTrace (tau2 T) ≤ C * Real.log Y ∧ ∀ i j, |(hSignSq T i j).im| ≤ C * Real.log Y := by
  obtain ⟨C₁, δ, hδ, hd⟩ := hG.base.decay
  obtain ⟨C₂, hC₂, hl⟩ := hG.low
  obtain ⟨K₁, e₁⟩ : ∃ K, K = (1 + 2 * |Real.log C₁ - Real.log (δ ^ 4 ^ g)|) / δ := ⟨_, rfl⟩
  obtain ⟨K₂, e₂⟩ : ∃ K, K = 1 + 2 * |Real.log C₂ - Real.log δ| := ⟨_, rfl⟩
  obtain ⟨K₃, e₃⟩ : ∃ K, K = 1 + 2 * |Real.log C₁ - Real.log 1| := ⟨_, rfl⟩
  refine ⟨K₁ + 2 * (K₂ + K₃ + C₂ * (2 + K₁)), fun T hT hr Y hY ⟨⟨U, hU, k1_2⟩, k2⟩ => ?_⟩
  obtain ⟨⟨i₀, d1⟩, d2, d3⟩ := hd _ hr
  have hC₁ : 0 < C₁ := hδ.trans_le (d1.trans (d2 i₀))
  have hYNonneg : 0 ≤ Y := by linarith
  have hL := half_le_log_of_two_le hY
  have n1 : δ ≤ ‖co M T‖ := d1.trans (coord_none_eq_thetaNull hT.1 i₀ ▸ norm_le_pi_norm (co M T) (none, i₀))
  have hCoNormLe : ‖co M T‖ ≤ Y * C₁ := (k2 none).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hC₁.le).2 fun c => by rw [coord_none_eq_thetaNull hT.1]; exact d2 c) hYNonneg)
  simp only [coord_none_eq_thetaNull hT.1] at k1_2
  have t1 : imaginaryTrace (tau2 T) ≤ K₁ * Real.log Y := by
    rw [e₁, div_mul_eq_mul_div, le_div_iff₀' hδ]
    exact le_log_bound_of_exp_decay (pow_pos hδ _) hC₁ hY
      ((pow_le_pow_left₀ hδ.le n1 _).trans (k1_2.trans (mul_le_mul_of_nonneg_left (d3 U hU) hYNonneg)))
  have p1 : 0 ≤ K₁ * Real.log Y := mul_nonneg (by rw [e₁]; positivity) (by linarith)
  have p2 : 0 ≤ K₂ * Real.log Y := mul_nonneg (by rw [e₂]; positivity) (by linarith)
  have hK3LogNonneg : 0 ≤ K₃ * Real.log Y := mul_nonneg (by rw [e₃]; positivity) (by linarith)
  have hC2Nonneg : 0 ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) := mul_nonneg hC₂.le (by linarith)
  have hI : ∀ o, |(quadraticFormValue (hSignSq T) o).im| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := fun o => by
    have hb : ‖fun c => co M T (o, c)‖ =
        Real.exp (-(Real.pi * (quadraticFormValue (hSignSq T) o).im)) * ‖eval2 M (tau2 T) (lowerUnit T *ᵥ normExponent o)‖ :=
      norm_eq_of_perm_scaled (Equiv.refl _) (Real.exp_pos _).le fun c => by
        rw [Equiv.refl_apply, coord_eq_levelTheta_mul_exp hT, norm_mul, norm_ex2, mul_comm, div_ofNat_im]
        congr 3; ring
    have hb' : ‖fun c => co M T (o, c)‖ ≤ ‖co M T‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => norm_le_pi_norm _ _
    obtain ⟨l1, routing_lower_bound⟩ := hl _ hr (lowerUnit T *ᵥ normExponent o)
    generalize (quadraticFormValue (hSignSq T) o).im = w at hb ⊢
    have u1 := le_log_bound_of_exp_decay (t := Real.pi * w) hδ hC₂ hY (n1.trans ((k2 o).trans (mul_le_mul_of_nonneg_left (by
      rw [hb, mul_comm]; exact mul_le_mul_of_nonneg_right routing_lower_bound (Real.exp_pos _).le) hYNonneg)))
    have hExpBound := le_log_bound_of_exp_decay (t := -(Real.pi * w) + -(C₂ * (1 + imaginaryTrace (tau2 T)))) one_pos hC₁ hY (by
      rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, one_le_div (Real.exp_pos _), Real.exp_add]
      exact (mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le).trans (hb.ge.trans (hb'.trans hCoNormLe)))
    rw [← e₂] at u1
    rw [← e₃] at hExpBound
    have hC2Le : C₂ * (1 + imaginaryTrace (tau2 T)) ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₂.le
    have u4 : |Real.pi * w| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos Real.pi_pos] at u4
    exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans u4
  refine ⟨by linarith, fun i j => ?_⟩
  rcases entry_eq_or_twice_entry_eq_polarization ((X.base_ad_cube_mul_vec g r).1 T hT).2.1 i j with h | ⟨o, h⟩
  · rw [h]; linarith [hI (degree4 i)]
  · have h1 := congrArg im h
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, sub_im] at h1
    have a1 := abs_le.1 (hI o)
    have a2 := abs_le.1 (hI (degree4 i))
    have a3 := abs_le.1 (hI (degree4 j))
    exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.2], by linarith [a1.2, a2.1, a3.1]⟩

theorem continuousOn_action2 {γ : SubFamily (g + r)} (h : FixesLowVectors γ) : ContinuousOn (act2 γ.1) (siegelBlockMatrices g r) := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (X.rho_inv_mul_rho g r).2.2.1 γ h
  obtain ⟨-, -, -, c1, c2, hChart, -⟩ := X.base_ad_cube_mul_vec g r
  have c0 : ContinuousOn (fun T : CoordinateFamily (g + r) => act2 γ₀.1 (tau2 T)) (siegelBlockMatrices g r) := by
    simp only [(X.routing_lower_bound g).1]
    exact ((X.routing_lower_bound g).2.2.2 _ ((X.routing_lower_bound g).2.1 γ₀).1).1.comp (continuous_id.matrix_submatrix _ _).continuousOn
      fun T hT => hT.2
  refine ContinuousOn.congr ?_ fun T hT => X.arithmetic_action_eq_model_coordinates h e hT
  generalize toR (intToRat γ₀.1) = A
  generalize realMatrix (b.map Int.cast) = B
  generalize realMatrix ((2 : ℚ)⁻¹ • c.map Int.cast) = C
  have hMulCont : Continuous fun v : IsPowerProductForm g r ℝ => A * v := continuous_const.matrix_mul continuous_id
  have hFormCont : Continuous fun v : IsPowerProductForm g r ℝ => (A * v)ᵀ * J (Fin g) ℝ * B - Bᵀ * J (Fin g) ℝ * (A * v) :=
    ((hMulCont.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_const).sub
      (continuous_const.matrix_mul hMulCont)
  have hHalfCont : Continuous fun v : IsPowerProductForm g r ℝ => (2 : ℝ)⁻¹ • scaledBoxBudget B (A * v) := hFormCont.const_smul (2 : ℝ)⁻¹
  have hSumCont : Continuous fun v : IsPowerProductForm g r ℝ => C + (2 : ℝ)⁻¹ • scaledBoxBudget B (A * v) := continuous_const.add hHalfCont
  have hMapCont : Continuous fun v : IsPowerProductForm g r ℝ => local_rules (C + (2 : ℝ)⁻¹ • scaledBoxBudget B (A * v)) := hSumCont.matrix_map continuous_ofReal
  exact hChart.comp_continuousOn (c0.prodMk (((hMulCont.comp_continuousOn c1).add continuousOn_const).prodMk
    (c2.add (hMapCont.comp_continuousOn c1))))

theorem exists_compact_representatives_of_compact (hG : Good g M c₀ 𝒯) (K : Set (PreservesUpper g r M → ℂ)) (hK : IsCompact K) (hO : ∀ x ∈ K, IsAdapted 𝒯 x) :
    ∃ K' ⊆ siegelBlockMatrices g r, IsCompact K' ∧ ∀ T ∈ siegelBlockMatrices g r, ∀ s : ℂ, s • co M T ∈ K → T ∈ orbitSet (degree_closure_realization g r M) K' := by
  classical
  obtain ⟨Y, hY, hYBound⟩ := exists_stageHyp_on_compact hK hO
  obtain ⟨C, hC⟩ := X.exists_log_height_bound (r := r) hG
  obtain ⟨G, hGf⟩ := X.finite_index_projStabilizer (g := g) (r := r) hG.grading_rep.1 (dvd_trans ⟨2, rfl⟩ hG.grading_rep.2.1)
  have hImageCompact : IsCompact ((fun p : CoordinateFamily g × IsPowerProductForm g r ℝ × CoordinateFamily r => point2 p.1 p.2.1 p.2.2) ''
      ({τ | IsReduced3 c₀ τ ∧ imaginaryTrace τ ≤ C * Real.log Y} ×ˢ (Metric.closedBall (0 : ℝ) 1).matrix ×ˢ
        ((Metric.closedBall (0 : ℂ) (1 + C * Real.log Y)).matrix ∩ {s | sᵀ = s}))) :=
    (((X.hTangent5 g).2.2.1 _ _ hG.red.1).prod ((isCompact_closedBall _ _).matrix.prod
      ((isCompact_closedBall _ _).matrix.inter_right (isClosed_eq continuous_id.matrix_transpose continuous_id)))).image
      (X.base_ad_cube_mul_vec g r).2.2.2.2.2.1
  generalize hK₀ : (fun p : CoordinateFamily g × IsPowerProductForm g r ℝ × CoordinateFamily r => point2 p.1 p.2.1 p.2.2) '' _ = K₀ at hImageCompact
  have k1_2 : K₀ ⊆ siegelBlockMatrices g r := by
    rw [← hK₀]
    rintro _ ⟨p, hp, rfl⟩
    exact ((X.base_ad_cube_mul_vec g r).2.1 _ hp.1.1.1 _ _ hp.2.2.2).1
  refine ⟨⋃ γ ∈ G.filter FixesLowVectors, act2 γ.1 '' K₀, Set.iUnion₂_subset fun γ hγ => ?_, (G.filter FixesLowVectors).isCompact_biUnion
    fun γ hγ => hImageCompact.image_of_continuousOn ((X.continuousOn_action2 (Finset.mem_filter.1 hγ).2).mono k1_2), fun T hT s hs => ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact X.arithmeticAction_mem_of_terms (Finset.mem_filter.1 hγ).2 (k1_2 hS)
  have s0 : s ≠ 0 := fun e => by
    obtain ⟨c, hc⟩ := (hO _ hs).2 none
    exact hc (by rw [e, zero_smul]; rfl)
  have hy := stageHyp_smul hG.base.card s⁻¹ (hYBound _ hs)
  rw [inv_smul_smul₀ s0] at hy
  obtain ⟨γ, h, m1, rho_inv_mul_rho, base_ad_cube_mul_vec, hPullData⟩ := (X.base_ad_cube_mul_vec g r).2.2.2.2.2.2 c₀ hG.red.2 T hT
  obtain ⟨b1, hTagCapacity⟩ := hC _ m1 rho_inv_mul_rho Y hY (X.stageHyp_of_fixesLow_action hG h hT hy)
  obtain ⟨γ', g1, g2, hGammaSpec⟩ := (hGf _ (X.fixes_low_inv h)).2
  have hGammaMem := (hGf γ' g2).1 _ hGammaSpec
  have hGammaAct := ((X.mem_projStabilizer_iff _).1 hGammaMem).1
  refine ⟨_, hGammaMem, act2 γ'.1 (act2 γ.1 T), Set.mem_biUnion (Finset.mem_filter.2 ⟨g1, g2⟩) ⟨_, ?_, rfl⟩, ?_⟩
  · rw [← hK₀]
    exact ⟨(_, _, _), ⟨⟨rho_inv_mul_rho, b1⟩, fun i j => mem_closedBall_zero_iff.2 (base_ad_cube_mul_vec i j), fun i j => mem_closedBall_zero_iff.2
      ((norm_le_abs_re_add_abs_im _).trans (add_le_add (hPullData i j) (hTagCapacity i j))), ((X.base_ad_cube_mul_vec g r).1 _ m1).2.1⟩,
      ((X.base_ad_cube_mul_vec g r).1 _ m1).1⟩
  · rw [← X.arithmeticAction_mul_apply hGammaAct g2 m1, ← X.arithmeticAction_mul_apply (X.fixes_low_mul hGammaAct g2) h hT,
      show γ' * (γ'⁻¹ * γ⁻¹) * γ'⁻¹ * γ' * γ = 1 by group, X.arithmeticAction_one_apply]

theorem coordinate_properties_of_theta_hypotheses : isBoundedMeasurable2 := by
  intro g r M c 𝒯 hG
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hG.grading_rep.2.1
  refine ⟨fun T hT => ⟨?_, fun o => ?_⟩, X.mono hG, X.mem_projStabilizer_iff, X.finite_index_projStabilizer hG.grading_rep.1 h2, X.hLiftCongr hG, X.sector_and_auxiliary_inputs hG, X.theta_tangent_eq_zero_of_proportional hG, ?_,
    X.exists_compact_representatives_of_compact hG⟩
  · simp only [coord_none_eq_thetaNull hT.1]
    exact hG.base.ratIndicator _ hT.2
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.hf g M hG.grading_rep.1 h2 (tau2 T) hT.2).1 (lowerUnit T *ᵥ normExponent o))
    exact ⟨i, by rw [coord_eq_levelTheta_mul_exp hT]; exact mul_ne_zero hi (ex_ne_zero _)⟩
  · obtain ⟨C, hC⟩ := X.exists_log_height_bound (r := r) hG
    refine ⟨C, fun T hT U hU Y hY k1_2 k2 i j => ?_⟩
    obtain ⟨γ, h, m1, rho_inv_mul_rho, -⟩ := (X.base_ad_cube_mul_vec g r).2.2.2.2.2.2 c hG.red.2 T hT
    obtain ⟨-, γ₀, b, c', -, e⟩ := (X.rho_inv_mul_rho g r).2.2.1 γ h
    have := (hC _ m1 rho_inv_mul_rho Y hY (X.stageHyp_of_fixesLow_action hG h hT ⟨⟨U, hU, k1_2⟩, k2⟩)).2 i j
    rwa [(X.action_components_of_decomp h e hT).2.2, Matrix.add_apply, add_im, local_rules, Matrix.map_apply, ofReal_im, add_zero] at this

end ThetaTransformationHypotheses

theorem stage_bound_of_value_context (routing_lower_bound : GramDeterminantBounds) (a2 : SecondAuxIndex) (hTangent5 : ReductionTheoryFacts) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (hf : RelativeScaledBasisBound) (b1 : hBOne)
    (law : ThetaTransformationLaw) : isBoundedMeasurable2 := ThetaTransformationHypotheses.coordinate_properties_of_theta_hypotheses ⟨routing_lower_bound, a2, hTangent5, m1, rho_inv_mul_rho, base_ad_cube_mul_vec, hPullData, hf, b1, law⟩

end MixedShimura2.B
