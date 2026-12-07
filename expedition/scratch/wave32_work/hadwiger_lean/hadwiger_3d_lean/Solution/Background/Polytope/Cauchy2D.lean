import Solution.Background.Polytope.Planar2D

open Set Metric MeasureTheory
open scoped Topology

namespace Hadwiger3D

noncomputable section

private lemma convex_mem_interior_comb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hDconv : Convex ℝ D) {a b : E} (ha : a ∈ interior D) (hb : b ∈ D)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t • a + (1 - t) • b ∈ interior D := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at ha ⊢
  rcases ha with ⟨r, hr, hball⟩
  refine ⟨t * r, mul_pos ht0 hr, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  let a' : E := a + t⁻¹ • (z - (t • a + (1 - t) • b))
  have ha' : a' ∈ D := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : a' - a = t⁻¹ • (z - (t • a + (1 - t) • b)) := by simp [a']
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
    calc t⁻¹ * ‖z - (t • a + (1 - t) • b)‖ < t⁻¹ * (t * r) :=
          mul_lt_mul_of_pos_left hz (inv_pos.mpr ht0)
      _ = r := by field_simp [ht0.ne']
  have hcomb := hDconv ha' hb ht0.le (show 0 ≤ 1 - t by linarith) (by ring)
  have heq : t • a' + (1 - t) • b = z := by
    simp only [a', smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  rwa [heq] at hcomb

lemma polytope_integral_abs_cos_sub (α₀ : ℝ) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), |Real.cos (α - α₀)| = 4 := by
  have hper : Function.Periodic (fun α : ℝ => |Real.cos α|) (2 * Real.pi) := fun α => by
    simp [Real.cos_add_two_pi]
  rw [intervalIntegral.integral_comp_sub_right (fun α => |Real.cos α|) α₀]
  have heq_shift : ∫ α in (0 - α₀)..(2 * Real.pi - α₀), |Real.cos α| =
      ∫ α in (0 : ℝ)..(2 * Real.pi), |Real.cos α| := by
    have h1 := hper.intervalIntegral_add_eq (-α₀) 0
    have h2 : -α₀ + 2 * Real.pi = 2 * Real.pi - α₀ := by ring
    simpa [h2] using h1
  rw [heq_shift]
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun α => |Real.cos α|) volume a b := fun a b =>
    (Real.continuous_cos.abs).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (Real.pi / 2))
    (hint (Real.pi / 2) (2 * Real.pi))]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (Real.pi / 2) (3 * Real.pi / 2))
    (hint (3 * Real.pi / 2) (2 * Real.pi))]
  have h1 : ∫ α in (0 : ℝ)..(Real.pi / 2), |Real.cos α| = 1 := by
    have hcongr : ∫ α in (0 : ℝ)..(Real.pi / 2), |Real.cos α| =
        ∫ α in (0 : ℝ)..(Real.pi / 2), Real.cos α := by
      apply intervalIntegral.integral_congr
      intro α hα
      rw [Set.uIcc_of_le (by positivity)] at hα
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩)
    rw [hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have h2 : ∫ α in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos α| = 2 := by
    have hcongr : ∫ α in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos α| =
        ∫ α in (Real.pi / 2)..(3 * Real.pi / 2), -Real.cos α := by
      apply intervalIntegral.integral_congr
      intro α hα
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hα
      have hle : Real.cos α ≤ 0 := by
        have hpos : 0 ≤ Real.cos (α - Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1], by linarith [hα.2]⟩
        rw [Real.cos_sub_pi] at hpos; linarith
      exact abs_of_nonpos hle
    rw [hcongr, intervalIntegral.integral_neg, integral_cos]
    have h3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [h3, Real.sin_pi_div_two]; norm_num
  have h3 : ∫ α in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos α| = 1 := by
    have hcongr : ∫ α in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos α| =
        ∫ α in (3 * Real.pi / 2)..(2 * Real.pi), Real.cos α := by
      apply intervalIntegral.integral_congr
      intro α hα
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hα
      have hge : 0 ≤ Real.cos α := by
        have hpos : 0 ≤ Real.cos (α - 2 * Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1], by linarith [hα.2, Real.pi_pos]⟩
        rwa [Real.cos_sub_two_pi] at hpos
      exact abs_of_nonneg hge
    rw [hcongr, integral_cos, Real.sin_two_pi]
    have hs3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hs3]; norm_num
  linarith

private lemma intervalIntegral_indicator_Ioo {a b lo hi : ℝ}
    (halo : a ≤ lo) (hlohi : lo ≤ hi) (hhib : hi ≤ b) :
    ∫ t in a..b, (Set.Ioo lo hi).indicator (fun _ => (1 : ℝ)) t = hi - lo := by
  have hab : a ≤ b := halo.trans (hlohi.trans hhib)
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo]
  have hinter : Set.Ioo lo hi ∩ Set.Ioc a b = Set.Ioo lo hi := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc, and_iff_left_iff_imp]
    intro ht; exact ⟨lt_of_le_of_lt halo ht.1, ht.2.le.trans hhib⟩
  rw [hinter, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le hlohi]

private lemma slice_frontier_card_two {w : S2} {D : Set (Perp w.1)}
    (hDcomp : IsCompact D) (hDconv : Convex ℝ D)
    {u u' : Perp w.1} (horth_u : IsOrthonormalPair u u')
    {q : Perp w.1} (hq_int : q ∈ interior D) {t : ℝ} (hq_t : inner ℝ q u = t) :
    ∃ z₁ z₂ : Perp w.1, z₁ ≠ z₂ ∧
      ∀ z : Perp w.1, (z ∈ frontier D ∧ inner ℝ z u = t) ↔ (z = z₁ ∨ z = z₂) := by
  have hu'_norm : ‖u'‖ = 1 := horth_u.2.1
  have hu'_orth : inner ℝ u u' = 0 := horth_u.2.2
  have hu'u_orth : inner ℝ u' u = 0 := by rw [real_inner_comm]; exact hu'_orth
  let S : Set ℝ := {s : ℝ | q + s • u' ∈ D}
  have hSclosed : IsClosed S :=
    hDcomp.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hSbdd : Bornology.IsBounded S := by
    obtain ⟨R, hR⟩ := hDcomp.isBounded.subset_closedBall q
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R, fun s hs => ?_⟩
    have h1 := hR hs
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu'_norm, mul_one,
      Real.norm_eq_abs] at h1
    rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  have hScomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hSclosed hSbdd
  have h0S : (0 : ℝ) ∈ S := by simpa [S] using interior_subset hq_int
  let sMin : ℝ := sInf S
  let sMax : ℝ := sSup S
  have hsMin_mem : sMin ∈ S := hSclosed.csInf_mem ⟨0, h0S⟩ hScomp.bddBelow
  have hsMax_mem : sMax ∈ S := hSclosed.csSup_mem ⟨0, h0S⟩ hScomp.bddAbove
  have h0_nbhd : ∃ δ : ℝ, 0 < δ ∧ (-δ) ∈ S ∧ δ ∈ S := by
    have hq' := hq_int
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq'
    rcases hq' with ⟨r, hr, hball⟩
    refine ⟨r / 2, by linarith, hball ?_, hball ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu'_norm, mul_one,
        Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]; linarith
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu'_norm, mul_one,
        Real.norm_of_nonneg (by linarith)]; linarith
  rcases h0_nbhd with ⟨δ, hδ, hnegδ, hposδ⟩
  have hsMin_neg : sMin < 0 := lt_of_le_of_lt (csInf_le hScomp.bddBelow hnegδ) (by linarith)
  have hsMax_pos : 0 < sMax := lt_of_lt_of_le hδ (le_csSup hScomp.bddAbove hposδ)
  refine ⟨q + sMin • u', q + sMax • u', ?_, ?_⟩
  · intro heq
    have h0 : (sMax - sMin) • u' = 0 := by
      have := sub_eq_zero.mpr heq.symm
      calc (sMax - sMin) • u' = (q + sMax • u') - (q + sMin • u') := by module
        _ = 0 := this
    rcases smul_eq_zero.mp h0 with h1 | h1
    · linarith
    · rw [h1, norm_zero] at hu'_norm; norm_num at hu'_norm
  · intro z
    constructor
    · rintro ⟨hz_fr, hzu⟩
      have hzD : z ∈ D := by have := hz_fr.1; rwa [hDcomp.isClosed.closure_eq] at this
      have hz_eq : z = q + inner ℝ (z - q) u' • u' := by
        have hexp := polytope_perp_expand horth_u (z - q)
        have h0 : inner ℝ (z - q) u = 0 := by rw [inner_sub_left, hzu, hq_t, sub_self]
        rw [h0, zero_smul, zero_add] at hexp
        exact eq_add_of_sub_eq' hexp
      set s : ℝ := inner ℝ (z - q) u'
      have hsS : s ∈ S := by change q + s • u' ∈ D; rwa [← hz_eq]
      have hs_lo : sMin ≤ s := csInf_le hScomp.bddBelow hsS
      have hs_hi : s ≤ sMax := le_csSup hScomp.bddAbove hsS
      by_contra hnot
      push Not at hnot
      have hs_gt : sMin < s := lt_of_le_of_ne hs_lo (fun h => hnot.1 (by rw [hz_eq, h]))
      have hs_lt : s < sMax := lt_of_le_of_ne hs_hi (fun h => hnot.2 (by rw [hz_eq, h]))
      have hz_int : z ∈ interior D := by
        rcases lt_trichotomy s 0 with hsneg | hs0 | hspos
        · have hcomb : z = (1 - s / sMin) • q + (1 - (1 - s / sMin)) • (q + sMin • u') := by
            rw [hz_eq]
            have hmul : (s / sMin) * sMin = s := div_mul_cancel₀ s hsMin_neg.ne
            calc q + s • u'
                = q + ((s / sMin) * sMin) • u' := by rw [hmul]
              _ = (1 - s / sMin) • q + (1 - (1 - s / sMin)) • (q + sMin • u') := by module
          rw [hcomb]
          have hfrac_pos : 0 < s / sMin := div_pos_of_neg_of_neg hsneg hsMin_neg
          have hfrac_lt : s / sMin < 1 := (div_lt_one_of_neg hsMin_neg).mpr hs_gt
          exact convex_mem_interior_comb hDconv hq_int hsMin_mem (by linarith) (by linarith)
        · rw [hz_eq, hs0, zero_smul, add_zero]; exact hq_int
        · have hcomb : z = (1 - s / sMax) • q + (1 - (1 - s / sMax)) • (q + sMax • u') := by
            rw [hz_eq]
            have hmul : (s / sMax) * sMax = s := div_mul_cancel₀ s hsMax_pos.ne'
            calc q + s • u'
                = q + ((s / sMax) * sMax) • u' := by rw [hmul]
              _ = (1 - s / sMax) • q + (1 - (1 - s / sMax)) • (q + sMax • u') := by module
          rw [hcomb]
          have hfrac_pos : 0 < s / sMax := div_pos hspos hsMax_pos
          have hfrac_lt : s / sMax < 1 := (div_lt_one hsMax_pos).mpr hs_lt
          exact convex_mem_interior_comb hDconv hq_int hsMax_mem (by linarith) (by linarith)
      exact hz_fr.2 hz_int
    · rintro (rfl | rfl)
      · refine ⟨?_, ?_⟩
        · rw [frontier, hDcomp.isClosed.closure_eq]
          refine ⟨hsMin_mem, fun hint => ?_⟩
          rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
          rcases hint with ⟨r, hr, hball⟩
          have hmem : sMin - r / 2 ∈ S := by
            change q + (sMin - r / 2) • u' ∈ D
            apply hball
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : (q + (sMin - r / 2) • u') - (q + sMin • u') = (-(r / 2)) • u' := by module
            rw [hsub, norm_smul, hu'_norm, mul_one, Real.norm_eq_abs, abs_neg,
              abs_of_pos (by linarith)]; linarith
          linarith [csInf_le hScomp.bddBelow hmem]
        · rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hq_t, hu'u_orth, mul_zero,
            add_zero]
      · refine ⟨?_, ?_⟩
        · rw [frontier, hDcomp.isClosed.closure_eq]
          refine ⟨hsMax_mem, fun hint => ?_⟩
          rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
          rcases hint with ⟨r, hr, hball⟩
          have hmem : sMax + r / 2 ∈ S := by
            change q + (sMax + r / 2) • u' ∈ D
            apply hball
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : (q + (sMax + r / 2) • u') - (q + sMax • u') = (r / 2) • u' := by module
            rw [hsub, norm_smul, hu'_norm, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
          linarith [le_csSup hScomp.bddAbove hmem]
        · rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hq_t, hu'u_orth, mul_zero,
            add_zero]

lemma polytope_proj_sum_along_dir (P : IrredundantPolytope) {w : S2} (hw : w ∈ P.genDirs)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    (hSigma : shadowBoundary P.carrier w.1 = ⋃ e ∈ P.shadowEdges w, P.edgeSegment e.1 e.2)
    (u : Perp w.1) (hu : ‖u‖ = 1) :
    ∑ e ∈ P.shadowEdges w, |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) u| =
      2 * (supportFn P.carrier (u : R3) + supportFn P.carrier (-(u : R3))) := by
  let D : Set (Perp w.1) := piW w.1 '' P.carrier
  have hDcomp : IsCompact D := P.compact.image (piW w.1).continuous
  have hDconv : Convex ℝ D := P.carrier_isConvexBody.2.1.linear_image (piW w.1).toLinearMap
  have h0int : (0 : Perp w.1) ∈ interior D :=
    piW_image_interior_subset w.1 P.carrier ⟨0, P.zero_mem_interior, map_zero _⟩
  have hPcomp : IsCompact P.carrier := P.compact
  have hPne : P.carrier.Nonempty := ⟨0, interior_subset P.zero_mem_interior⟩
  have hsb_eq := shadowBoundary_eq_frontier_inter_preimage P.carrier_isConvexBody w
  have hpi_inner : ∀ y : R3, inner ℝ (piW w.1 y) u = inner ℝ y (u : R3) := fun y => by
    rw [real_inner_comm, inner_perp_piW, real_inner_comm]
  let b : ℝ := supportFn P.carrier (u : R3)
  let a : ℝ := -supportFn P.carrier (-(u : R3))
  obtain ⟨x_max, hx_maxP, hx_max_eq⟩ : ∃ x ∈ P.carrier, inner ℝ x (u : R3) = b :=
    exists_mem_supportFn_eq hPcomp hPne (u : R3)
  obtain ⟨x_min, hx_minP, hx_min_eq⟩ : ∃ x ∈ P.carrier, inner ℝ x (u : R3) = a := by
    obtain ⟨x, hx, hx_eq⟩ := exists_mem_supportFn_eq hPcomp hPne (-(u : R3))
    rw [inner_neg_right] at hx_eq
    exact ⟨x, hx, by dsimp only [a]; linarith⟩
  have hbounds_D : ∀ z ∈ D, a ≤ inner ℝ z u ∧ inner ℝ z u ≤ b := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hpi_inner]
    refine ⟨?_, inner_le_supportFn hPcomp hy (u : R3)⟩
    have h1 := inner_le_supportFn hPcomp hy (-(u : R3))
    rw [inner_neg_right] at h1
    dsimp only [a]; linarith
  have ha_neg : a < 0 := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0int
    rcases h0int with ⟨r, hr, hball⟩
    have hz : (-(r / 2)) • u ∈ D := hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by linarith), hu, mul_one]; linarith)
    have hle := (hbounds_D _ hz).1
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu] at hle
    linarith
  have hb_pos : 0 < b := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0int
    rcases h0int with ⟨r, hr, hball⟩
    have hz : (r / 2) • u ∈ D := hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith),
        hu, mul_one]; linarith)
    have hge := (hbounds_D _ hz).2
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu] at hge
    linarith
  let u' : Perp w.1 := (-inner ℝ u e2) • e1 + (inner ℝ u e1) • e2
  have hu'_orth : inner ℝ u u' = 0 := by
    simp only [u', inner_add_right, inner_smul_right]; ring
  have hu'_norm : ‖u'‖ = 1 := by
    have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact horth.2.2
    have hsq : ‖u'‖ ^ 2 = 1 := by
      rw [polytope_norm_sq_perp_expand horth u']
      have h1 : inner ℝ u' e1 = -inner ℝ u e2 := by
        simp [u', inner_add_left, inner_smul_left, horth.1, h21]
      have h2 : inner ℝ u' e2 = inner ℝ u e1 := by
        simp [u', inner_add_left, inner_smul_left, horth.2.1, horth.2.2]
      rw [h1, h2]
      have hu_sq := polytope_norm_sq_perp_expand horth u
      rw [hu, one_pow] at hu_sq
      linarith
    nlinarith [norm_nonneg u']
  have horth_u : IsOrthonormalPair u u' := ⟨hu, hu'_norm, hu'_orth⟩
  let tp : Fin P.M × Fin P.M → ℝ := fun e => inner ℝ (piW w.1 (P.edgeP e)) u
  let tq : Fin P.M × Fin P.M → ℝ := fun e => inner ℝ (piW w.1 (P.edgeQ e)) u
  let lo : Fin P.M × Fin P.M → ℝ := fun e => min (tp e) (tq e)
  let hi : Fin P.M × Fin P.M → ℝ := fun e => max (tp e) (tq e)
  have hslice_two : ∀ t ∈ Set.Ioo a b,
      ∃ z₁ z₂ : Perp w.1, z₁ ≠ z₂ ∧
        ∀ z : Perp w.1, (z ∈ frontier D ∧ inner ℝ z u = t) ↔ (z = z₁ ∨ z = z₂) := by
    intro t ht
    have hqt : ∃ q : Perp w.1, q ∈ interior D ∧ inner ℝ q u = t := by
      rcases lt_trichotomy t 0 with hneg | rfl | hpos
      · refine ⟨(t / a) • piW w.1 x_min, ?_, ?_⟩
        · exact polytope_convex_smul_mem_interior hDconv h0int ⟨x_min, hx_minP, rfl⟩
            (div_nonneg_of_nonpos hneg.le ha_neg.le)
            ((div_lt_one_of_neg ha_neg).mpr ht.1)
        · rw [inner_smul_left, RCLike.conj_to_real, hpi_inner, hx_min_eq]
          exact div_mul_cancel₀ t ha_neg.ne
      · exact ⟨0, h0int, inner_zero_left u⟩
      · refine ⟨(t / b) • piW w.1 x_max, ?_, ?_⟩
        · exact polytope_convex_smul_mem_interior hDconv h0int ⟨x_max, hx_maxP, rfl⟩
            (div_nonneg hpos.le hb_pos.le)
            ((div_lt_one hb_pos).mpr ht.2)
        · rw [inner_smul_left, RCLike.conj_to_real, hpi_inner, hx_max_eq]
          exact div_mul_cancel₀ t hb_pos.ne'
    rcases hqt with ⟨q, hq_int, hq_t⟩
    exact slice_frontier_card_two hDcomp hDconv horth_u hq_int hq_t
  let B : Finset ℝ := (P.shadowEdges w).biUnion fun e => {tp e, tq e}
  have hsum_two : ∀ t ∈ Set.Ioo a b, t ∉ (B : Set ℝ) →
      ∑ e ∈ P.shadowEdges w, (Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ)) t = 2 := by
    intro t ht htB
    obtain ⟨z₁, z₂, hz12, hslice⟩ := hslice_two t ht
    let F : Finset (Fin P.M × Fin P.M) :=
      (P.shadowEdges w).filter (fun e => t ∈ Set.Ioo (lo e) (hi e))
    have hsum_eq_card :
        ∑ e ∈ P.shadowEdges w, (Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ)) t =
          (F.card : ℝ) := by
      simp only [Set.indicator_apply, F, Finset.sum_boole]
    rw [hsum_eq_card]
    let φ : Fin P.M × Fin P.M → Perp w.1 := fun e =>
      (1 - (t - tp e) / (tq e - tp e)) • piW w.1 (P.edgeP e) +
      ((t - tp e) / (tq e - tp e)) • piW w.1 (P.edgeQ e)
    have hlam : ∀ e ∈ F, let μ := (t - tp e) / (tq e - tp e); 0 < μ ∧ μ < 1 := by
      intro e he
      have hmem := (Finset.mem_filter.mp he).2
      dsimp only [lo, hi] at hmem
      rcases lt_or_gt_of_ne (show tp e ≠ tq e by
        intro heq; rw [heq, min_self, max_self] at hmem; linarith [hmem.1, hmem.2]) with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hmem
        exact ⟨div_pos (by linarith [hmem.1]) (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith [hmem.2])⟩
      · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hmem
        exact ⟨div_pos_of_neg_of_neg (by linarith [hmem.2]) (by linarith),
          (div_lt_one_of_neg (by linarith)).mpr (by linarith [hmem.1])⟩
    have hcard_eq : F.card = ({z₁, z₂} : Finset (Perp w.1)).card := by
      refine Finset.card_bij (fun e _ => φ e) ?_ ?_ ?_
      · intro e he
        have heEw : e ∈ P.shadowEdges w := (Finset.mem_filter.mp he).1
        have he_edge : e ∈ P.edgeFinset := ((P.mem_shadowEdges w e).mp heEw).1
        obtain ⟨hμ0, hμ1⟩ := hlam e he
        set μ : ℝ := (t - tp e) / (tq e - tp e)
        let x : R3 := (1 - μ) • P.edgeP e + μ • P.edgeQ e
        have hx_open : x ∈ openSegment ℝ (P.edgeP e) (P.edgeQ e) :=
          ⟨1 - μ, μ, by linarith, hμ0, by ring, rfl⟩
        have hx_seg : x ∈ P.edgeSegment e.1 e.2 := by
          rw [P.edgeSegment_eq_segment he_edge]; exact openSegment_subset_segment ℝ _ _ hx_open
        have hx_Sigma : x ∈ shadowBoundary P.carrier w.1 :=
          P.edgeSegment_subset_shadowBoundary heEw hx_seg
        have hx_frD : piW w.1 x ∈ frontier D := by
          have htmp := hx_Sigma; rw [hsb_eq] at htmp; exact htmp.2
        have hpi_x : piW w.1 x = φ e := by simp only [x, φ, map_add, map_smul, μ]
        have hfr : φ e ∈ frontier D := by rwa [← hpi_x]
        have hinner : inner ℝ (φ e) u = t := by
          have hne : tq e - tp e ≠ 0 := by
            intro h0
            have hmem := (Finset.mem_filter.mp he).2
            have heq : tp e = tq e := by linarith
            simp only [lo, hi, heq, min_self, max_self] at hmem
            linarith [hmem.1, hmem.2]
          simp only [φ, inner_add_left, inner_smul_left, RCLike.conj_to_real]
          change (1 - (t - tp e) / (tq e - tp e)) * tp e + ((t - tp e) / (tq e - tp e)) * tq e = t
          field_simp [hne]; ring
        have hor := (hslice (φ e)).mp ⟨hfr, hinner⟩
        simpa [Finset.mem_insert, Finset.mem_singleton] using hor
      · intro e₁ he₁ e₂ he₂ heq
        have he₁Ew : e₁ ∈ P.shadowEdges w := (Finset.mem_filter.mp he₁).1
        have he₂Ew : e₂ ∈ P.shadowEdges w := (Finset.mem_filter.mp he₂).1
        have he₁_edge := ((P.mem_shadowEdges w e₁).mp he₁Ew).1
        have he₂_edge := ((P.mem_shadowEdges w e₂).mp he₂Ew).1
        obtain ⟨hμ₁0, hμ₁1⟩ := hlam e₁ he₁
        obtain ⟨hμ₂0, hμ₂1⟩ := hlam e₂ he₂
        let x₁ : R3 := (1 - (t - tp e₁) / (tq e₁ - tp e₁)) • P.edgeP e₁ +
          ((t - tp e₁) / (tq e₁ - tp e₁)) • P.edgeQ e₁
        let x₂ : R3 := (1 - (t - tp e₂) / (tq e₂ - tp e₂)) • P.edgeP e₂ +
          ((t - tp e₂) / (tq e₂ - tp e₂)) • P.edgeQ e₂
        have hx₁_open : x₁ ∈ openSegment ℝ (P.edgeP e₁) (P.edgeQ e₁) :=
          ⟨_, _, by linarith, hμ₁0, by ring, rfl⟩
        have hx₂_open : x₂ ∈ openSegment ℝ (P.edgeP e₂) (P.edgeQ e₂) :=
          ⟨_, _, by linarith, hμ₂0, by ring, rfl⟩
        have hx₁_Sigma : x₁ ∈ shadowBoundary P.carrier w.1 :=
          P.edgeSegment_subset_shadowBoundary he₁Ew
            (P.edgeSegment_eq_segment he₁_edge ▸ openSegment_subset_segment ℝ _ _ hx₁_open)
        have hx₂_Sigma : x₂ ∈ shadowBoundary P.carrier w.1 :=
          P.edgeSegment_subset_shadowBoundary he₂Ew
            (P.edgeSegment_eq_segment he₂_edge ▸ openSegment_subset_segment ℝ _ _ hx₂_open)
        have hpi_eq : piW w.1 x₁ = piW w.1 x₂ := by
          have h1 : piW w.1 x₁ = φ e₁ := by simp [x₁, φ, map_add, map_smul]
          have h2 : piW w.1 x₂ = φ e₂ := by simp [x₂, φ, map_add, map_smul]
          rw [h1, h2]; exact heq
        have hx12 : x₁ = x₂ := P.piW_injOn_shadowBoundary hw hx₁_Sigma hx₂_Sigma hpi_eq
        by_contra hne
        exact Set.disjoint_left.mp (P.openSegment_disjoint he₁_edge he₂_edge hne) hx₁_open (hx12 ▸ hx₂_open)
      · intro z hz
        have hzor : z = z₁ ∨ z = z₂ := by simpa [Finset.mem_insert, Finset.mem_singleton] using hz
        obtain ⟨hz_fr, hzu⟩ := (hslice z).mpr hzor
        have hzD : z ∈ D := by have := hz_fr.1; rwa [hDcomp.isClosed.closure_eq] at this
        rcases hzD with ⟨x, hxP, rfl⟩
        have hx_fr : x ∈ frontier P.carrier := by
          have hcl : IsClosed P.carrier := P.compact.isClosed
          rw [frontier, hcl.closure_eq]
          exact ⟨hxP, fun hint => hz_fr.2 (piW_image_interior_subset w.1 P.carrier ⟨x, hint, rfl⟩)⟩
        have hx_Sigma : x ∈ shadowBoundary P.carrier w.1 := by
          rw [hsb_eq]; exact ⟨hx_fr, hz_fr⟩
        rw [hSigma] at hx_Sigma
        rcases mem_iUnion₂.mp hx_Sigma with ⟨e, heEw, hxe⟩
        have he_edge := ((P.mem_shadowEdges w e).mp heEw).1
        rw [P.edgeSegment_eq_segment he_edge] at hxe
        rcases hxe with ⟨c₁, c₂, hc₁, hc₂, hc12, rfl⟩
        have htp_ne : t ≠ tp e := fun heq => htB (by
          rw [Finset.mem_coe, Finset.mem_biUnion]
          exact ⟨e, heEw, by simp [heq]⟩)
        have htq_ne : t ≠ tq e := fun heq => htB (by
          rw [Finset.mem_coe, Finset.mem_biUnion]
          exact ⟨e, heEw, by simp [heq]⟩)
        have ht_comb : t = c₁ * tp e + c₂ * tq e := by
          have h1 := hzu.symm
          simp only [map_add, map_smul, inner_add_left, inner_smul_left, RCLike.conj_to_real] at h1
          exact h1
        have hc1_pos : 0 < c₁ := lt_of_le_of_ne hc₁ fun h0 => by
          have hc2_1 : c₂ = 1 := by linarith
          rw [← h0, hc2_1, zero_mul, one_mul, zero_add] at ht_comb
          exact htq_ne ht_comb
        have hc2_pos : 0 < c₂ := lt_of_le_of_ne hc₂ fun h0 => by
          have hc1_1 : c₁ = 1 := by linarith
          rw [← h0, hc1_1, one_mul, zero_mul, add_zero] at ht_comb
          exact htp_ne ht_comb
        have hne_pq : tq e - tp e ≠ 0 := by
          intro h0
          have heq : tq e = tp e := by linarith
          rw [heq] at ht_comb
          have : c₁ * tp e + c₂ * tp e = tp e := by
            calc c₁ * tp e + c₂ * tp e = (c₁ + c₂) * tp e := by ring
              _ = tp e := by rw [hc12, one_mul]
          exact htp_ne (ht_comb.trans this)
        have hc2_eq : c₂ = (t - tp e) / (tq e - tp e) := by
          have hc1_eq : c₁ = 1 - c₂ := by linarith
          rw [hc1_eq] at ht_comb
          have : c₂ * (tq e - tp e) = t - tp e := by linarith
          exact eq_div_of_mul_eq hne_pq this
        have ht_ioo : t ∈ Set.Ioo (lo e) (hi e) := by
          dsimp only [lo, hi]
          have h3 : c₁ * tp e + c₂ * tp e = tp e := by linear_combination hc12 * tp e
          have h4 : c₁ * tq e + c₂ * tq e = tq e := by linear_combination hc12 * tq e
          rcases lt_or_gt_of_ne (sub_ne_zero.mp hne_pq).symm with hlt | hgt
          · rw [min_eq_left hlt.le, max_eq_right hlt.le]
            have h1 : c₂ * tp e < c₂ * tq e := mul_lt_mul_of_pos_left hlt hc2_pos
            have h2 : c₁ * tp e < c₁ * tq e := mul_lt_mul_of_pos_left hlt hc1_pos
            exact ⟨by linarith, by linarith⟩
          · rw [min_eq_right hgt.le, max_eq_left hgt.le]
            have h1 : c₁ * tq e < c₁ * tp e := mul_lt_mul_of_pos_left hgt hc1_pos
            have h2 : c₂ * tq e < c₂ * tp e := mul_lt_mul_of_pos_left hgt hc2_pos
            exact ⟨by linarith, by linarith⟩
        refine ⟨e, Finset.mem_filter.mpr ⟨heEw, ht_ioo⟩, ?_⟩
        simp only [φ, ← hc2_eq, map_add, map_smul]
        have h1c : 1 - c₂ = c₁ := by linarith
        rw [h1c]
    rw [hcard_eq, Finset.card_pair hz12]
    norm_num
  have hB_null : volume (B : Set ℝ) = 0 := B.finite_toSet.measure_zero volume
  have hae : ∀ᵐ t ∂volume.restrict (Set.uIoc a b),
      (∑ e ∈ P.shadowEdges w, (Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ)) t) = 2 := by
    have h1 : ∀ᵐ t ∂volume.restrict (Set.uIoc a b), t ∉ (B : Set ℝ) := by
      rw [ae_iff]; simp only [not_not]
      exact nonpos_iff_eq_zero.mp
        ((Measure.restrict_apply_le (Set.uIoc a b) (B : Set ℝ)).trans_eq hB_null)
    have h2 : ∀ᵐ t ∂volume.restrict (Set.uIoc a b), t ≠ b := by
      rw [ae_iff]; simp only [not_not]
      exact nonpos_iff_eq_zero.mp
        ((Measure.restrict_apply_le (Set.uIoc a b) {b}).trans_eq (measure_singleton b))
    have h3 : ∀ᵐ t ∂volume.restrict (Set.uIoc a b), t ∈ Set.Ioc a b := by
      rw [Set.uIoc_of_le (by linarith : a ≤ b)]
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [h1, h2, h3] with t htB htb htIoc
    exact hsum_two t ⟨htIoc.1, lt_of_le_of_ne htIoc.2 htb⟩ htB
  have hint_eq : ∫ t in a..b,
      (∑ e ∈ P.shadowEdges w, (Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ)) t) =
      ∫ t in a..b, (2 : ℝ) :=
    intervalIntegral.integral_congr_ae (by
      filter_upwards [ae_imp_of_ae_restrict hae] with t ht hmem
      exact ht hmem)
  have hint_ind : ∀ e ∈ P.shadowEdges w,
      IntervalIntegrable ((Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ))) volume a b := by
    intro e _
    have hI : IntegrableOn ((Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ)))
        (Set.uIoc a b) volume :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioo
    rwa [intervalIntegrable_iff]
  rw [intervalIntegral.integral_finsetSum hint_ind, intervalIntegral.integral_const, smul_eq_mul]
    at hint_eq
  have hterm : ∀ e ∈ P.shadowEdges w,
      ∫ t in a..b, (Set.Ioo (lo e) (hi e)).indicator (fun _ => (1 : ℝ)) t =
        |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) u| := by
    intro e he
    have he_edge := ((P.mem_shadowEdges w e).mp he).1
    have hpD : piW w.1 (P.edgeP e) ∈ D := ⟨P.edgeP e, (P.edgeP_mem_edgeSegment he_edge).1, rfl⟩
    have hqD : piW w.1 (P.edgeQ e) ∈ D := ⟨P.edgeQ e, (P.edgeQ_mem_edgeSegment he_edge).1, rfl⟩
    have hpb := hbounds_D _ hpD
    have hqb := hbounds_D _ hqD
    rw [intervalIntegral_indicator_Ioo (le_min hpb.1 hqb.1) min_le_max (max_le hpb.2 hqb.2)]
    rw [map_sub, inner_sub_left]
    change max (tp e) (tq e) - min (tp e) (tq e) = |tq e - tp e|
    rcases le_total (tp e) (tq e) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]; ring
  rw [Finset.sum_congr rfl hterm] at hint_eq
  rw [hint_eq]
  simp only [a, b]; ring

/-- **Cauchy's planar perimeter formula** (`03/`, lines 811–821):
For `w ∈ P.genDirs` and orthonormal `(e1, e2)` in `w⊥`, the perimeter of `D_w = π_w(P)` satisfies
both `∑_{e ∈ E_P(w)} ‖π_w(q_e - p_e)‖₂ = ∫_0^π (h_{D_w}(u(α)) + h_{D_w}(-u(α))) dα` and
`= ∫_0^{2π} h_P(u(α)) dα`. -/
theorem polytope_cauchy_2d_aux (P : IrredundantPolytope) {w : S2} (hw : w ∈ P.genDirs)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2)
    (hSigma : shadowBoundary P.carrier w.1 = ⋃ e ∈ P.shadowEdges w, P.edgeSegment e.1 e.2) :
    ∑ e ∈ P.edgeFinset,
      (if inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 then
        ‖piW w.1 (P.edgeQ e - P.edgeP e)‖ else 0) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), supportFn P.carrier (uVec e1 e2 α : R3) := by
  have hPne : P.carrier.Nonempty := ⟨0, interior_subset P.zero_mem_interior⟩
  have hcont_h : Continuous (supportFn P.carrier) := supportFn_continuous P.compact hPne
  have hcont_u : Continuous (fun α : ℝ => (uVec e1 e2 α : R3)) := by
    have : (fun α : ℝ => (uVec e1 e2 α : R3)) =
        fun α : ℝ => Real.cos α • (e1 : R3) + Real.sin α • (e2 : R3) := by
      ext α; simp [uVec]
    rw [this]
    exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hpt : ∀ α : ℝ,
      ∑ e ∈ P.shadowEdges w, |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) (uVec e1 e2 α)| =
        2 * (supportFn P.carrier (uVec e1 e2 α : R3) +
          supportFn P.carrier (-(uVec e1 e2 α : R3))) := fun α =>
    polytope_proj_sum_along_dir P hw horth hSigma (uVec e1 e2 α) (polytope_norm_uVec horth α)
  have hint_eq : ∫ α in (0 : ℝ)..(2 * Real.pi),
      (∑ e ∈ P.shadowEdges w, |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) (uVec e1 e2 α)|) =
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        2 * (supportFn P.carrier (uVec e1 e2 α : R3) +
          supportFn P.carrier (-(uVec e1 e2 α : R3))) :=
    intervalIntegral.integral_congr fun α _ => hpt α
  have hlhs_int : ∀ e ∈ P.shadowEdges w,
      IntervalIntegrable (fun α => |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) (uVec e1 e2 α)|)
        volume 0 (2 * Real.pi) := fun e _ => by
    have hcont : Continuous (fun α => |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) (uVec e1 e2 α)|) :=
      ((continuous_const.inner ((Real.continuous_cos.smul continuous_const).add
        (Real.continuous_sin.smul continuous_const)))).abs
    exact hcont.intervalIntegrable _ _
  have hlhs_term : ∀ e ∈ P.shadowEdges w,
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) (uVec e1 e2 α)| =
        4 * ‖piW w.1 (P.edgeQ e - P.edgeP e)‖ := by
    intro e he
    have he_edge := ((P.mem_shadowEdges w e).mp he).1
    have hv_ne : piW w.1 (P.edgeQ e - P.edgeP e) ≠ 0 := by
      rw [map_sub]; exact sub_ne_zero.mpr (P.piW_edgeP_ne_edgeQ hw he_edge).symm
    obtain ⟨α₀, hα₀⟩ := polytope_exists_angle_of_ne_zero horth hv_ne
    have hrew : ∀ α : ℝ, |inner ℝ (piW w.1 (P.edgeQ e - P.edgeP e)) (uVec e1 e2 α)| =
        ‖piW w.1 (P.edgeQ e - P.edgeP e)‖ * |Real.cos (α - α₀)| := by
      intro α
      conv_lhs => rw [hα₀]
      rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_nonneg (norm_nonneg _)]
      congr 1
      have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact horth.2.2
      have hdot : inner ℝ (uVec e1 e2 α₀) (uVec e1 e2 α) = Real.cos (α - α₀) := by
        simp only [uVec, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, horth.1, horth.2.1, horth.2.2,
          h21, one_pow, mul_one, mul_zero, add_zero, zero_add, Real.cos_sub]
      rw [hdot]
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul, polytope_integral_abs_cos_sub α₀]
    ring
  rw [intervalIntegral.integral_finsetSum hlhs_int, Finset.sum_congr rfl hlhs_term,
    ← Finset.mul_sum] at hint_eq
  have hrhs_int1 : IntervalIntegrable (fun α => supportFn P.carrier (uVec e1 e2 α : R3))
      volume 0 (2 * Real.pi) := (hcont_h.comp hcont_u).intervalIntegrable _ _
  have hrhs_int2 : IntervalIntegrable (fun α => supportFn P.carrier (-(uVec e1 e2 α : R3)))
      volume 0 (2 * Real.pi) := (hcont_h.comp hcont_u.neg).intervalIntegrable _ _
  have hneg_eq : ∫ α in (0 : ℝ)..(2 * Real.pi), supportFn P.carrier (-(uVec e1 e2 α : R3)) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), supportFn P.carrier (uVec e1 e2 α : R3) := by
    have h1 : ∀ α : ℝ, supportFn P.carrier (-(uVec e1 e2 α : R3)) =
        supportFn P.carrier (uVec e1 e2 (α + Real.pi) : R3) := fun α => by
      congr 1; simp [polytope_uVec_add_pi]
    simp_rw [h1]
    rw [intervalIntegral.integral_comp_add_right
      (fun α => supportFn P.carrier (uVec e1 e2 α : R3)) Real.pi]
    have hper : Function.Periodic (fun α => supportFn P.carrier (uVec e1 e2 α : R3)) (2 * Real.pi) :=
      fun α => by simp [polytope_uVec_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq Real.pi 0
    have hsum : Real.pi + 2 * Real.pi = 2 * Real.pi + Real.pi := by ring
    simpa [hsum] using hshift
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hrhs_int1 hrhs_int2,
    hneg_eq] at hint_eq
  have hfinal : ∑ e ∈ P.shadowEdges w, ‖piW w.1 (P.edgeQ e - P.edgeP e)‖ =
      ∫ α in (0 : ℝ)..(2 * Real.pi), supportFn P.carrier (uVec e1 e2 α : R3) := by
    linarith
  simpa only [IrredundantPolytope.shadowEdges, Finset.sum_filter] using hfinal

end

end Hadwiger3D
