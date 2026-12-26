/- Reading edition
Establishes weighted scaling laws for polynomial systems, including analyticity, root
multiplicities, local branch counts and transport of frames under unit complex scalings.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Metric Polynomial

namespace ArithmeticCore.MilnorWood2.RootMonodromy

variable {k d : ℕ}

private lemma coeff_monic_polynomial (b : Fin d → ℂ) (n : ℕ) :
    (monicPolyOfCoeffs b).coeff n = if h : n < d then b ⟨n, h⟩ else if n = d then 1 else 0 := by
  simp only [monicPolyOfCoeffs, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases h : n < d
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp [h, h.ne]
    · intro i _ hi
      simp only [ite_eq_right_iff]
      intro hn
      exact absurd (Fin.ext hn.symm) hi
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro i _
      simp only [ite_eq_right_iff]
      intro hn
      exact absurd (hn ▸ i.2) h

private lemma nat_degree_monic_polynomial (b : Fin d → ℂ) : (monicPolyOfCoeffs b).natDegree = d := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have h1 : ¬N < d := by omega
    have h2 : N ≠ d := by omega
    simp [coeff_monic_polynomial, h1, h2]
  · apply le_natDegree_of_ne_zero
    simp [coeff_monic_polynomial]

private lemma scaled_monic_polynomial_eq_scale_roots (κ : ℂ) (u : WeightedPlaneAndMonicCoefficients k d) :
    monicPolyOfCoeffs (WeightedPlaneAndMonicCoefficients.scale_transfer_props κ u).2 = (monicPolyOfCoeffs u.2).scaleRoots (κ ^ k) := by
  ext n
  rw [coeff_scaleRoots, nat_degree_monic_polynomial, coeff_monic_polynomial, coeff_monic_polynomial]
  split_ifs with h h'
  · simp only [WeightedPlaneAndMonicCoefficients.scale_transfer_props]
    rw [← pow_mul]
    ring
  · simp [h']
  · simp

private lemma nat_degree_f (u : WeightedPlaneAndMonicCoefficients k d) (T : ℂ) : (u.F T).natDegree = k := by
  have hle : (u.F T).natDegree ≤ k := by
    unfold WeightedPlaneAndMonicCoefficients.F
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (natDegree_X_pow_le _) (by simp))) ?_)
    exact natDegree_sum_le_of_forall_le _ _ fun p _ =>
      (natDegree_C_mul_X_pow_le _ _).trans p.1.2.is_lt.le
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  · refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
    simp only [WeightedPlaneAndMonicCoefficients.F, coeff_add, coeff_sub, coeff_X_pow_self, coeff_C, finsetSum_coeff,
      coeff_C_mul_X_pow]
    rw [Finset.sum_eq_zero fun p _ => by simp [p.1.2.is_lt.ne']]
    simp [hk.ne']

private lemma weighted_monomial_scale3 (κ x T Z : ℂ) {a b e : ℕ} (h : e + (a * k + b * (k + 1)) = k * (k + 1)) :
    κ ^ e * x * (κ ^ k * T) ^ a * (κ ^ (k + 1) * Z) ^ b = (κ ^ (k + 1)) ^ k * (x * T ^ a * Z ^ b) := by
  rw [← pow_mul, mul_comm (k + 1) k, ← h]
  ring

private lemma eval_scaled_f (κ T Z : ℂ) (u : WeightedPlaneAndMonicCoefficients k d) :
    eval (κ ^ (k + 1) * Z) ((WeightedPlaneAndMonicCoefficients.scale_transfer_props κ u).F (κ ^ k * T)) = (κ ^ (k + 1)) ^ k * eval Z (u.F T) := by
  simp only [WeightedPlaneAndMonicCoefficients.F, WeightedPlaneAndMonicCoefficients.scale_transfer_props, eval_add, eval_sub, eval_pow, eval_X, eval_C,
    eval_finsetSum, eval_mul]
  rw [mul_add ((κ ^ (k + 1)) ^ k), Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun p _ => weighted_monomial_scale3 _ _ _ _ (Nat.sub_add_cancel p.2.le)

private lemma scaled_f_eq_scale_roots {κ : ℂ} (hκ : κ ≠ 0) (u : WeightedPlaneAndMonicCoefficients k d) (T : ℂ) :
    (WeightedPlaneAndMonicCoefficients.scale_transfer_props κ u).F (κ ^ k * T) = (u.F T).scaleRoots (κ ^ (k + 1)) := by
  refine Polynomial.funext fun W => ?_
  obtain ⟨Z, rfl⟩ : ∃ Z, W = κ ^ (k + 1) * Z := ⟨W / κ ^ (k + 1), by field_simp⟩
  rw [eval_scaled_f, scaleRoots_eval_mul, nat_degree_f]

private lemma separable_scale_roots_iff {p : ℂ[X]} {s : ℂ} (hs : s ≠ 0) :
    (p.scaleRoots s).Separable ↔ p.Separable := by
  by_cases hp : p = 0
  · subst hp
    simp
  have hq : p.scaleRoots s ≠ 0 := scaleRoots_ne_zero hp s
  rw [← nodup_roots_iff_of_splits hq (IsAlgClosed.splits _),
    ← nodup_roots_iff_of_splits hp (IsAlgClosed.splits _), roots_scaleRoots _ (IsUnit.mk0 _ hs)]
  exact Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hs)

private lemma is_root_scale_roots_mul_iff {p : ℂ[X]} {s : ℂ} (hs : s ≠ 0) (Y : ℂ) :
    (p.scaleRoots s).IsRoot (s * Y) ↔ p.IsRoot Y := by
  simp [IsRoot, scaleRoots_eval_mul, hs]

private def weightedScaleHomeomorph (k : ℕ) {κ : ℂ} (hκ : κ ≠ 0) : ℂ × ℂ ≃ₜ ℂ × ℂ :=
  (Homeomorph.mulLeft₀ (κ ^ k) (pow_ne_zero _ hκ)).prodCongr
    (Homeomorph.mulLeft₀ (κ ^ (k + 1)) (pow_ne_zero _ hκ))

private lemma weighted_scale_homeomorph_apply {κ : ℂ} (hκ : κ ≠ 0) (z : ℂ × ℂ) :
    weightedScaleHomeomorph k hκ z = (κ ^ k * z.1, κ ^ (k + 1) * z.2) := rfl

private lemma weighted_scale_mem_curve_iff {κ : ℂ} (hκ : κ ≠ 0) (u : WeightedPlaneAndMonicCoefficients k d) (O : Set ℂ) (z : ℂ × ℂ) :
    weightedScaleHomeomorph k hκ z ∈ (WeightedPlaneAndMonicCoefficients.scale_transfer_props κ u).separableRootLocus O ↔ z ∈ u.separableRootLocus ((κ ^ k * ·) ⁻¹' O) := by
  obtain ⟨T, Y⟩ := z
  simp only [weighted_scale_homeomorph_apply, WeightedPlaneAndMonicCoefficients.separableRootLocus, Set.mem_ofPred_eq, mem_preimage]
  rw [scaled_f_eq_scale_roots hκ, separable_scale_roots_iff (pow_ne_zero _ hκ), is_root_scale_roots_mul_iff (pow_ne_zero _ hκ)]

private lemma scaled_curve_eq_image {κ : ℂ} (hκ : κ ≠ 0) (u : WeightedPlaneAndMonicCoefficients k d) (O : Set ℂ) :
    (WeightedPlaneAndMonicCoefficients.scale_transfer_props κ u).separableRootLocus O = weightedScaleHomeomorph k hκ '' u.separableRootLocus ((κ ^ k * ·) ⁻¹' O) := by
  ext w
  constructor
  · intro hw
    refine ⟨(weightedScaleHomeomorph k hκ).symm w, ?_, (weightedScaleHomeomorph k hκ).apply_symm_apply w⟩
    rw [← weighted_scale_mem_curve_iff hκ, Homeomorph.apply_symm_apply]
    exact hw
  · rintro ⟨z, hz, rfl⟩
    exact (weighted_scale_mem_curve_iff hκ u O z).2 hz

private lemma preimage_mul_punctured_ball {a : ℂ} (ha : a ≠ 0) (β : ℂ) (r : ℝ) :
    (a * ·) ⁻¹' (ball (a * β) r \ {a * β}) = ball β (r / ‖a‖) \ {β} := by
  ext T
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  simp only [mem_preimage, Set.mem_sdiff, mem_ball, dist_eq_norm, mem_singleton_iff, ← mul_sub, norm_mul,
    mul_right_inj' ha, lt_div_iff₀ ha', mul_comm ‖a‖]

private lemma card_connected_components_eq_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : Nat.card (ConnectedComponents X) = Nat.card (ConnectedComponents Y) := by
  refine Nat.card_congr ⟨h.continuous.connectedComponentsMap, h.symm.continuous.connectedComponentsMap,
    fun x => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, h.symm_apply_apply]
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe y
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, h.apply_symm_apply]

private lemma card_connected_components_image_homeomorph (e : ℂ × ℂ ≃ₜ ℂ × ℂ) (A : Set (ℂ × ℂ)) :
    Nat.card (ConnectedComponents (e '' A)) = Nat.card (ConnectedComponents A) :=
  (card_connected_components_eq_of_homeomorph (e.image A)).symm

private lemma eventually_div_nhds_gt_zero_iff {c : ℝ} (hc : 0 < c) (P : ℝ → Prop) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), P (r / c)) ↔ ∀ᶠ r in 𝓝[>] (0 : ℝ), P r := by
  have hDivTendsto : Tendsto (· / c) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun r hr => div_pos hr hc⟩
    exact ((continuous_id.div_const c).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (· * c) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun r hr => mul_pos hr hc⟩
    exact ((continuous_id.mul_const c).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  constructor
  · intro h
    filter_upwards [hmul.eventually h] with r hr
    simpa [mul_div_cancel_right₀ r hc.ne'] using hr
  · intro h
    exact hDivTendsto.eventually h

private lemma local_component_count_scale_iff {κ : ℂ} (hκ : κ ≠ 0) (u : WeightedPlaneAndMonicCoefficients k d) (β : ℂ) (n : ℕ) :
    (WeightedPlaneAndMonicCoefficients.scale_transfer_props κ u).HasLocalBranchCount (κ ^ k * β) n ↔ u.HasLocalBranchCount β n := by
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ hκ
  have hcard : ∀ r : ℝ, Nat.card (ConnectedComponents ((WeightedPlaneAndMonicCoefficients.scale_transfer_props κ u).separableRootLocus (ball (κ ^ k * β) r \ {κ ^ k * β}))) =
      Nat.card (ConnectedComponents (u.separableRootLocus (ball β (r / ‖κ ^ k‖) \ {β}))) := by
    intro r
    rw [scaled_curve_eq_image hκ, preimage_mul_punctured_ball ha, card_connected_components_image_homeomorph]
  unfold WeightedPlaneAndMonicCoefficients.HasLocalBranchCount
  simp only [hcard]
  exact eventually_div_nhds_gt_zero_iff (norm_pos_iff.mpr ha) fun r =>
    Nat.card (ConnectedComponents (u.separableRootLocus (ball β r \ {β}))) = n

private lemma root_multiplicity_scaled_monic_polynomial {κ : ℂ} (hκ : κ ≠ 0) (u : WeightedPlaneAndMonicCoefficients k d) (β : ℂ) :
    (monicPolyOfCoeffs (WeightedPlaneAndMonicCoefficients.scale_transfer_props κ u).2).rootMultiplicity (κ ^ k * β) = (monicPolyOfCoeffs u.2).rootMultiplicity β := by
  rw [scaled_monic_polynomial_eq_scale_roots, Polynomial.rootMultiplicity_scaleRoots]
  exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (pow_ne_zero k hκ)

private lemma is_normalized_scale_iff {κ : ℂ} (hκ : κ ≠ 0) (u : WeightedPlaneAndMonicCoefficients k d) (β : ℂ) :
    (WeightedPlaneAndMonicCoefficients.scale_transfer_props κ u).HasTotalMultiplicity (κ ^ k * β) ↔ u.HasTotalMultiplicity β := by
  simp only [WeightedPlaneAndMonicCoefficients.HasTotalMultiplicity, local_component_count_scale_iff hκ, root_multiplicity_scaled_monic_polynomial hκ]

private lemma matched_generated_scale_iff {κ : ℂ} (hκ : κ ≠ 0) (u : WeightedPlaneAndMonicCoefficients k d) :
    (WeightedPlaneAndMonicCoefficients.scale_transfer_props κ u).MatchedGenerated ↔ u.MatchedGenerated := by
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ hκ
  constructor
  · intro h β
    exact (is_normalized_scale_iff hκ u β).1 (h _)
  · intro h β
    have := (is_normalized_scale_iff hκ u (β / κ ^ k)).2 (h _)
    rwa [mul_div_cancel₀ _ ha] at this

private lemma growth_function_scale_iff {κ : ℂ} (hκ : κ ≠ 0) (u : WeightedPlaneAndMonicCoefficients k d) :
    (WeightedPlaneAndMonicCoefficients.scale_transfer_props κ u).Good ↔ u.Good := by
  unfold WeightedPlaneAndMonicCoefficients.Good
  rw [matched_generated_scale_iff hκ, scaled_monic_polynomial_eq_scale_roots, separable_scale_roots_iff (pow_ne_zero _ hκ)]

private lemma weighted_scale_symm_apply {κ : ℂ} (hκ : κ ≠ 0) (z : ℂ × ℂ) :
    (weightedScaleHomeomorph k hκ).symm z = ((κ ^ k)⁻¹ * z.1, (κ ^ (k + 1))⁻¹ * z.2) := rfl

private lemma preimage_mul_ball_of_norm_one {a : ℂ} (ha : ‖a‖ = 1) (β : ℂ) (r : ℝ) :
    (a * ·) ⁻¹' ball (a * β) r = ball β r := by
  ext T
  simp only [mem_preimage, mem_ball, dist_eq_norm, ← mul_sub, norm_mul, ha, one_mul]

private lemma frame_scale_of_norm_one {κ : ℂ} (hκ : ‖κ‖ = 1) {v : ℂ → WeightedPlaneAndMonicCoefficients k d} {β : ℂ}
    {b : ℂ × ℂ × ℂ → Fin k → ℂ} (hb : WeightedPlaneAndMonicCoefficients.IsFrame2 v β b) :
    WeightedPlaneAndMonicCoefficients.IsFrame2 (fun s => WeightedPlaneAndMonicCoefficients.scale_transfer_props κ (v s)) (κ ^ k * β)
      (fun w => b (w.1, (weightedScaleHomeomorph k (norm_ne_zero_iff.mp (hκ ▸ one_ne_zero))).symm w.2)) := by
  have hKappaNe9 : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ hKappaNe9
  have hb' : κ ^ (k + 1) ≠ 0 := pow_ne_zero _ hKappaNe9
  have hna : ‖κ ^ k‖ = 1 := by rw [norm_pow, hκ, one_pow]
  obtain ⟨χ, hChiSpec, hChiAux, hChiEq⟩ := hb
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq ((κ ^ k) ^ d)⁻¹ two_pos
  have hOmegaNeZero : ω ≠ 0 := by
    rintro rfl
    exact inv_ne_zero (pow_ne_zero d ha) (by simpa using hω.symm)
  have hβ : κ ^ k * β / κ ^ k = β := by field_simp
  refine ⟨fun w => ω * χ (w.1, w.2 / κ ^ k), ?_, ?_, ?_⟩
  · have hCont23 : ContinuousAt (fun w : ℂ × ℂ => (w.1, w.2 / κ ^ k)) (0, κ ^ k * β) := by fun_prop
    exact continuousAt_const.mul (hChiSpec.comp_of_eq hCont23 (by simp only [hβ]))
  · simpa only [hβ] using mul_ne_zero hOmegaNeZero hChiAux
  · filter_upwards [hChiEq] with s ⟨han, ⟨M, hM⟩, hEval81⟩
    refine ⟨?_, ⟨M, ?_⟩, ?_⟩
    · intro z hz
      have hz' : (weightedScaleHomeomorph k hKappaNe9).symm z ∈ (v s).separableRootLocus univ := by
        have := (weighted_scale_mem_curve_iff hKappaNe9 (v s) univ ((weightedScaleHomeomorph k hKappaNe9).symm z)).mp
          (by rwa [Homeomorph.apply_symm_apply])
        rwa [preimage_univ] at this
      have hCont23 : AnalyticAt ℂ (fun w : ℂ × ℂ × ℂ => (w.1, (weightedScaleHomeomorph k hKappaNe9).symm w.2)) (s, z) := by
        simp only [weighted_scale_symm_apply]
        exact analyticAt_fst.prod ((analyticAt_const.mul (analyticAt_fst.comp analyticAt_snd)).prod
          (analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd)))
      exact AnalyticAt.comp (g := b) (f := fun w : ℂ × ℂ × ℂ => (w.1, (weightedScaleHomeomorph k hKappaNe9).symm w.2))
        (han _ hz') hCont23
    · intro z hz
      have hz' : (weightedScaleHomeomorph k hKappaNe9).symm z ∈ (v s).separableRootLocus (ball β 1) := by
        have := (weighted_scale_mem_curve_iff hKappaNe9 (v s) (ball (κ ^ k * β) 1) ((weightedScaleHomeomorph k hKappaNe9).symm z)).mp
          (by rwa [Homeomorph.apply_symm_apply])
        rwa [preimage_mul_ball_of_norm_one hna] at this
      exact hM _ hz'
    · intro T hT
      obtain ⟨T₀, rfl⟩ : ∃ T₀, T = κ ^ k * T₀ := ⟨T / κ ^ k, by field_simp⟩
      have hF := scaled_f_eq_scale_roots hKappaNe9 (v s) T₀
      have hsep : ((v s).F T₀).Separable := by
        rwa [hF, separable_scale_roots_iff hb'] at hT
      have hsum : ∀ a a' : Fin k,
          ((((WeightedPlaneAndMonicCoefficients.scale_transfer_props κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (weightedScaleHomeomorph k hKappaNe9).symm (κ ^ k * T₀, Y)) a *
              b (s, (weightedScaleHomeomorph k hKappaNe9).symm (κ ^ k * T₀, Y)) a').sum) =
          ((((v s).F T₀).roots.map fun Y => b (s, T₀, Y) a * b (s, T₀, Y) a').sum) := by
        intro a a'
        rw [hF, roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hb'), Multiset.map_map]
        congr 2
        ext Y
        simp only [Function.comp_apply, weighted_scale_symm_apply, inv_mul_cancel_left₀ ha,
          inv_mul_cancel_left₀ hb']
      have hMatrixEq : (Matrix.of fun a a' : Fin k =>
          ((((WeightedPlaneAndMonicCoefficients.scale_transfer_props κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (weightedScaleHomeomorph k hKappaNe9).symm (κ ^ k * T₀, Y)) a *
              b (s, (weightedScaleHomeomorph k hKappaNe9).symm (κ ^ k * T₀, Y)) a').sum)) =
          Matrix.of fun a a' : Fin k => ((((v s).F T₀).roots.map fun Y => b (s, T₀, Y) a * b (s, T₀, Y) a').sum) := by
        ext a a'
        exact hsum a a'
      show (Matrix.of fun a a' : Fin k =>
          ((((WeightedPlaneAndMonicCoefficients.scale_transfer_props κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (weightedScaleHomeomorph k hKappaNe9).symm (κ ^ k * T₀, Y)) a *
              b (s, (weightedScaleHomeomorph k hKappaNe9).symm (κ ^ k * T₀, Y)) a').sum)).det =
        (monicPolyOfCoeffs (WeightedPlaneAndMonicCoefficients.scale_transfer_props κ (v s)).2).eval (κ ^ k * T₀) * (ω * χ (s, κ ^ k * T₀ / κ ^ k)) ^ 2
      rw [hMatrixEq, hEval81 T₀ hsep, scaled_monic_polynomial_eq_scale_roots, scaleRoots_eval_mul, nat_degree_monic_polynomial,
        mul_div_cancel_left₀ _ ha, mul_pow, hω]
      field_simp

private lemma separated_fiber_of_unit_scale {κ : ℂ} (hκ : ‖κ‖ = 1) {v : ℂ → WeightedPlaneAndMonicCoefficients k d}
    (h : WeightedPlaneAndMonicCoefficients.HasSeparatedExceptionalFiber fun s => WeightedPlaneAndMonicCoefficients.scale_transfer_props κ (v s)) : WeightedPlaneAndMonicCoefficients.HasSeparatedExceptionalFiber v := by
  have hKappaNe9 : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ hKappaNe9
  have hna : ‖κ ^ k‖ = 1 := by rw [norm_pow, hκ, one_pow]
  obtain ⟨β, n, hnorm, hBetaProp, hBetaAux, hsep⟩ := h
  obtain ⟨β₀, rfl⟩ : ∃ β₀, β = κ ^ k * β₀ := ⟨β / κ ^ k, by field_simp⟩
  refine ⟨β₀, n, fun β' hβ' => ?_, (local_component_count_scale_iff hKappaNe9 _ _ _).mp hBetaProp, ?_, fun b hb => ?_⟩
  · exact (is_normalized_scale_iff hKappaNe9 _ _).mp (hnorm _ fun h => hβ' (mul_left_cancel₀ ha h))
  · rwa [root_multiplicity_scaled_monic_polynomial hKappaNe9] at hBetaAux
  · obtain ⟨c, hc, hr⟩ := hsep _ (frame_scale_of_norm_one hκ hb)
    refine ⟨c, hc, ?_⟩
    filter_upwards [hr] with r hr z hz z' hz' hEq100 hnot
    set e := weightedScaleHomeomorph k hKappaNe9 with he
    have hS : (WeightedPlaneAndMonicCoefficients.scale_transfer_props κ (v 0)).separableRootLocus (ball (κ ^ k * β₀) r \ {κ ^ k * β₀}) =
        e '' (v 0).separableRootLocus (ball β₀ r \ {β₀}) := by
      rw [scaled_curve_eq_image hKappaNe9, preimage_mul_punctured_ball ha, hna, div_one]
    have hmem : ∀ w ∈ (v 0).separableRootLocus (ball β₀ r \ {β₀}),
        e w ∈ (WeightedPlaneAndMonicCoefficients.scale_transfer_props κ (v 0)).separableRootLocus (ball (κ ^ k * β₀) r \ {κ ^ k * β₀}) :=
      fun w hw => hS ▸ mem_image_of_mem e hw
    have hout : e z' ∉ connectedComponentIn ((WeightedPlaneAndMonicCoefficients.scale_transfer_props κ (v 0)).separableRootLocus
        (ball (κ ^ k * β₀) r \ {κ ^ k * β₀})) (e z) := by
      rw [hS, ← Homeomorph.image_connectedComponentIn e hz]
      rintro ⟨w, hw, hwe⟩
      exact hnot (e.injective hwe ▸ hw)
    have key := hr (e z) (hmem z hz) (e z') (hmem z' hz')
      (by simp only [he, weighted_scale_homeomorph_apply, hEq100]) hout
    simpa only [Homeomorph.symm_apply_apply] using key

private lemma analyticOnNhd_scale :
    AnalyticOnNhd ℂ (fun w : ℂ × WeightedPlaneAndMonicCoefficients k d => WeightedPlaneAndMonicCoefficients.scale_transfer_props w.1 w.2) univ := by
  intro w _
  simp only [WeightedPlaneAndMonicCoefficients.scale_transfer_props]
  refine AnalyticAt.prod ?_ ?_
  · rw [analyticAt_pi_iff]
    intro p
    exact (analyticAt_fst.pow _).mul (((ContinuousLinearMap.proj p).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt w)
  · rw [analyticAt_pi_iff]
    intro i
    exact (analyticAt_fst.pow _).mul (((ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt w)

private lemma scale_one (u : WeightedPlaneAndMonicCoefficients k d) : WeightedPlaneAndMonicCoefficients.scale_transfer_props 1 u = u := by
  exact Prod.ext (funext fun p => by simp [WeightedPlaneAndMonicCoefficients.scale_transfer_props]) (funext fun i => by simp [WeightedPlaneAndMonicCoefficients.scale_transfer_props])

private lemma scale_mul (κ κ' : ℂ) (u : WeightedPlaneAndMonicCoefficients k d) :
    WeightedPlaneAndMonicCoefficients.scale_transfer_props (κ' * κ) u = WeightedPlaneAndMonicCoefficients.scale_transfer_props κ' (WeightedPlaneAndMonicCoefficients.scale_transfer_props κ u) := by
  exact Prod.ext (funext fun p => by simp only [WeightedPlaneAndMonicCoefficients.scale_transfer_props]; ring)
    (funext fun i => by simp only [WeightedPlaneAndMonicCoefficients.scale_transfer_props]; ring)

private lemma scaleRoots_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (r : ℂ) :
    (∏ i ∈ s, f i).scaleRoots r = ∏ i ∈ s, (f i).scaleRoots r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_scaleRoots]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_scaleRoots_of_noZeroDivisors, ih]

private lemma scaled_monic_factorization (κ : ℂ) (u : WeightedPlaneAndMonicCoefficients k d) (y : Fin d → ℂ)
    (hy : monicPolyOfCoeffs u.2 = ∏ i, (X - C (y i))) : monicPolyOfCoeffs (WeightedPlaneAndMonicCoefficients.scale_transfer_props κ u).2 = ∏ i, (X - C (κ ^ k * y i)) := by
  rw [scaled_monic_polynomial_eq_scale_roots, hy, scaleRoots_finset_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [X_sub_C_scaleRoots, mul_comm]

theorem scale_props_of_cells : ScalePropertiesOfCells := fun _ k d =>
  ⟨analyticOnNhd_scale, fun u κ => ⟨scale_one u, fun κ' => scale_mul κ κ' u,
    fun y hy => scaled_monic_factorization κ u y hy,
    fun hκ => ⟨fun T => by rw [scaled_f_eq_scale_roots hκ, separable_scale_roots_iff (pow_ne_zero _ hκ)],
      matched_generated_scale_iff hκ u, growth_function_scale_iff hκ u⟩,
    fun hκ _ h => separated_fiber_of_unit_scale hκ h⟩⟩

end ArithmeticCore.MilnorWood2.RootMonodromy
