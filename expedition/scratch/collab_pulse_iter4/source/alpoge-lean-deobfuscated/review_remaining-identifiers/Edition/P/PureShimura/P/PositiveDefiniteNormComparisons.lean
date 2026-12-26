/- Reading edition
Compares Euclidean norms with positive definite quadratic forms and functional calculus
values, bounds eigenvectors of adjoint operators below, and bounds norms of domain points
by a Killing pairing.
-/

import P.PureShimura.E.ExponentialOrbitDescriptions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.DomainOrbitGeometry
open Matrix PureShimura2.L
open NormedSpace (exp)
variable {n : ℕ} {Q T : SquareMatrix n ℝ} {L : LieLattice2 n} {y b : Vec2 n ℝ}
theorem exists_mulVec_norm_bound (A : SquareMatrix n ℝ) : ∃ K, 0 < K ∧ ∀ x, ‖A *ᵥ x‖ ≤ K * ‖x‖ := A.mulVecLin.toContinuousLinearMap.bound
theorem norm_sq_le_posDef_form (h : Q.PosDef) : ∃ R, 0 < R ∧ ∀ v, ‖v‖ ^ 2 ≤ R * (v ⬝ᵥ Q *ᵥ v) := by
  obtain ⟨R, hRNonneg3, hR⟩ := (hCompact2 h 1 (S := {x | x ⬝ᵥ Q *ᵥ x ≤ 1}) (isClosed_le (by fun_prop) continuous_const)
    fun _ => id).isBounded.exists_pos_norm_le
  refine ⟨R ^ 2, by positivity, fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | d
  · simp
  have p : 0 < v ⬝ᵥ Q *ᵥ v := h.dotProduct_mulVec_pos d
  have s := Real.sqrt_pos.2 p
  have := hR ((√(v ⬝ᵥ Q *ᵥ v))⁻¹ • v) (by
    rw [Set.mem_setOf_eq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt p.le,
      smul_eq_mul, inv_mul_cancel₀ p.ne'])
  rw [norm_smul, norm_inv, Real.norm_of_nonneg s.le, inv_mul_le_iff₀ s] at this
  have := pow_le_pow_left₀ (norm_nonneg v) this 2
  rwa [mul_pow, Real.sq_sqrt p.le, mul_comm] at this
theorem functional_calculus_form (c : RestIndex Q T) (f : ℝ → ℝ) (y : Vec2 n ℝ) : (c.F f *ᵥ y) ⬝ᵥ Q *ᵥ c.F f *ᵥ y = y ⬝ᵥ Q *ᵥ c.F (f * f) *ᵥ y := by
  rw [map_mul, mulVec_mulVec y Q (_ * _), ← mul_assoc, ← c.sym, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y,
    vecMul_transpose]
theorem form_le_of_spectral_ineq (c : RestIndex Q T) {f g : ℝ → ℝ} {r s : ℝ} (h : ∀ a ∈ c.s, r * f a < s * g a) (y : Vec2 n ℝ) :
    r * y ⬝ᵥ Q *ᵥ c.F f *ᵥ y ≤ s * y ⬝ᵥ Q *ᵥ c.F g *ᵥ y := by
  have : 0 ≤ y ⬝ᵥ _ := (c.pos (s • g - r • f) fun a m => sub_pos.2 (h a m)).posSemidef.dotProduct_mulVec_nonneg y
  rwa [← mulVec_mulVec, map_sub, map_smul, map_smul, sub_mulVec, smul_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, mulVec_smul,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, sub_nonneg] at this
theorem eigenvector_norm_lower_bound (L : LieLattice2 n) (y : Vec2 n ℝ) : ∃ ε, 0 < ε ∧ ∀ e, e ≠ 0 → ad L ℝ (realPeriodCoords L y e) *ᵥ e = e → ε ≤ ‖e‖ := by
  have c : Continuous fun e => (1 - ad L ℝ (realPeriodCoords L y e)).det := by unfold realPeriodCoords; fun_prop
  obtain ⟨ε, e0, k⟩ := Metric.eventually_nhds_iff.1 ((c.continuousAt (x := 0)).eventually_ne (y := 0) (by simp [realPeriodCoords, ad_zero]))
  exact ⟨ε, e0, fun e d s => not_lt.1 fun l => d (eq_zero_of_mulVec_eq_zero (k (by rwa [dist_zero_right])) (by
    rw [sub_mulVec, s, one_mulVec, sub_self]))⟩
theorem norm_le_killing_pairing (h : y ∈ periodPoints2 L) : ∃ C, 0 < C ∧ ∀ x ∈ hermitianDomain2 L y, ‖x‖ ≤ C * -(y ⬝ᵥ killingMatrix2 L ℝ *ᵥ x) := by
  obtain ⟨R, hRNonneg3, hR⟩ := norm_sq_le_posDef_form (hodgeMetric_posDef2 h)
  obtain ⟨ε, e0, he⟩ := eigenvector_norm_lower_bound L y
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε ∧ (y ≠ 0 → δ ≤ ‖y‖) := by
    rcases eq_or_ne y 0 with d | d
    exacts [⟨ε, e0, le_rfl, fun k => (k d).elim⟩, ⟨_, lt_min e0 (norm_pos_iff.2 d), min_le_left _ _, fun _ => min_le_right _ _⟩]
  refine ⟨2 * R / δ, by positivity, fun x m => ?_⟩
  rw [(hermitianDomain_complexModel_eq_image h).1] at m
  obtain ⟨b, m, rfl⟩ := m
  obtain ⟨Y, p, e, -⟩ := cayley_eq_exp_ad h m
  rcases eq_or_ne y 0 with d | d
  · rw [e, d]; simp
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) (p.sym h)
  obtain ⟨t, t1, o, k⟩ := spec h p c
  obtain ⟨μ, m0, m1, hDeltaLe⟩ : ∃ μ, 0 ≤ μ ∧ (∀ a : t, |a.1| ≤ μ) ∧ δ ≤ ‖c.E μ *ᵥ y‖ := by
    rcases t.eq_empty_or_nonempty with rfl | q
    · refine ⟨0, le_rfl, by simp, (d2 d).trans_eq (congrArg _ (c.proj_mulVec_of_eigen ?_).symm)⟩
      rw [k.trans (Finset.sum_of_isEmpty _), ad_zero, zero_mulVec, zero_smul]
    · have := t1 _ (t.max'_mem q)
      exact ⟨_, this.1.le, fun a => (abs_of_pos (t1 _ a.2).1).trans_le (t.le_max' _ a.2),
        d1.trans (he _ this.2 (o.pre_finiteness_statement_holds ⟨_, t.max'_mem q⟩))⟩
  have w := Real.exp_pos μ
  have h2 := form_le_of_spectral_ineq c (f := Real.exp * Real.exp) (g := Real.exp) (r := 1) (s := 2 * Real.exp μ) (fun a q => by
    obtain ⟨v, d, s⟩ := c.norm_charpoly_root_le a q
    have := Real.exp_le_exp.2 (o.le h Subtype.val m0 m1 ((congrArg (ad L ℝ · *ᵥ v) k).symm.trans s) d)
    have := Real.exp_pos a
    rw [Pi.mul_apply]
    nlinarith) y
  obtain ⟨g, g1, g2⟩ : ∃ g : ℝ → ℝ, c.E μ = c.F g ∧ ∀ a, Real.exp μ * (g * g) a < 2 * Real.exp a := ⟨_, rfl, fun a => by
    have := Real.exp_pos a
    by_cases q : a = μ <;> simp [q] <;> linarith⟩
  have h4 := form_le_of_spectral_ineq c (fun a _ => g2 a) y
  rw [← functional_calculus_form] at h2 h4
  have h1 := hR (c.F Real.exp *ᵥ y)
  have h3 := (pow_le_pow_left₀ d0.le hDeltaLe 2).trans (hR _)
  have : -(y ⬝ᵥ killingMatrix2 L ℝ *ᵥ c.F Real.exp *ᵥ y) = y ⬝ᵥ extendModuli L y *ᵥ c.F Real.exp *ᵥ y := by
    generalize c.F Real.exp *ᵥ y = x
    rw [extendModuli, ← involution_transpose_killing h, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec y (_)ᵀ, vecMul_transpose, involution_mulVec_self]
  rw [e, (ex_eq_exp_value c).1, this, div_mul_eq_mul_div, le_div_iff₀ d0]
  rw [← g1] at h4
  generalize y ⬝ᵥ extendModuli L y *ᵥ c.F Real.exp *ᵥ y = P at h2 h4 ⊢
  have h5 : Real.exp μ * δ ^ 2 ≤ 2 * R * P := by
    linarith [mul_le_mul_of_nonneg_left h3 w.le, mul_le_mul_of_nonneg_left h4 hRNonneg3.le]
  have hRPNonneg : 0 ≤ 2 * R * P := le_trans (by positivity) h5
  have h7 : ‖c.F Real.exp *ᵥ y‖ ^ 2 ≤ 2 * R * P * Real.exp μ := by linarith [mul_le_mul_of_nonneg_left h2 hRNonneg3.le]
  refine (sq_le_sq₀ (by positivity) hRPNonneg).1 ?_
  linarith [mul_le_mul_of_nonneg_left h5 hRPNonneg, mul_le_mul_of_nonneg_right h7 (sq_nonneg δ)]
theorem exists_point5 : DominatingRationalVectorExists := fun D => by
  obtain ⟨C, C0, h⟩ := norm_le_killing_pairing D.mem
  obtain ⟨K, K0, k⟩ := exists_mulVec_norm_bound (killingMatrix2 D.L ℝ)
  obtain ⟨N, hN⟩ : ∃ N, N = (D.n * K + 1) * C := ⟨_, rfl⟩
  refine ⟨fun i => round (N * D.y₀ i), fun x m => ?_⟩
  have := Finset.sum_le_card_nsmul Finset.univ (fun i => (round (N * D.y₀ i) - N * D.y₀ i) *
      (killingMatrix2 D.L ℝ *ᵥ x) i) (K * ‖x‖) fun i _ => (le_abs_self _).trans (by
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))).trans
      ((norm_le_pi_norm (killingMatrix2 D.L ℝ *ᵥ x) i).trans (k x)))
  have h' := mul_le_mul_of_nonneg_left (h x m) (show 0 ≤ D.n * K + 1 by positivity)
  rw [← mul_assoc, ← hN] at h'
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, Finset.card_fin, nsmul_eq_mul] at this
  simp only [bounded_generated_field_properties, dotProduct, countable_algebraicClosure_rat, matrixCentralizer, Rat.cast_intCast] at h' ⊢
  linarith
theorem eventual_domain_and_chart_bounds (h : y ∈ periodPoints2 L) (p : weightAt L y b) {B : ℝ} (k : ∀ r : ℝ, ‖exp (ad L ℝ (r • b)) *ᵥ y‖ ≤ B) : b = 0 := by
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) (p.sym h)
  obtain ⟨t, t1, -, e⟩ := spec h p c
  refine e.trans (Finset.sum_eq_zero fun a _ => False.elim ?_)
  obtain ⟨a0, d⟩ := t1 _ a.2
  obtain ⟨K, K0, hK⟩ := exists_mulVec_norm_bound (c.E a)
  obtain ⟨u, hu⟩ : ∃ u, u = K * B / ‖c.E a *ᵥ y‖ := ⟨_, rfl⟩
  have := (hK _).trans (mul_le_mul_of_nonneg_left (k (u / a)) K0.le)
  rw [ad_smul, show (u / a) • ad L ℝ b = c.F ((u / a) • id) by rw [map_smul, c.id], c.exp, mulVec_mulVec,
    show c.E a * c.F _ = c.F _ * c.E a from ((Commute.all _ _).map c.F).eq, ← mulVec_mulVec, c.map_mem2 (c.mulVec_proj_eigen a y), norm_smul,
    ← le_div_iff₀ (norm_pos_iff.2 d), ← hu] at this
  simp only [Function.comp, Pi.smul_apply, id, smul_eq_mul, div_mul_cancel₀ _ a0.ne', Real.norm_eq_abs, Real.abs_exp] at this
  linarith [Real.add_one_le_exp u]
theorem zilber_pink_main : HeightSizeComparisons := by
  intro D t U y N v ht h pj
  have hMem := killing_orthogonal_extends_to_real_span (pj.2 t).2
  rw [show countable_algebraicClosure_rat ((N : ℚ) • matrixCentralizer t - matrixCentralizer (v *ᵥ t)) = (N : ℝ) • countable_algebraicClosure_rat (matrixCentralizer t) - countable_algebraicClosure_rat (matrixCentralizer (v *ᵥ t)) from funext fun i => by simp [countable_algebraicClosure_rat]] at hMem
  simp only [sub_dotProduct, smul_dotProduct, sub_eq_zero, smul_eq_mul] at hMem
  generalize countable_algebraicClosure_rat (matrixCentralizer t) = T at ht hMem
  obtain ⟨f, hf⟩ : ∃ f : Vec2 D.n ℝ →L[ℝ] ℝ, ∀ x, T ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = f x :=
    ⟨(toBilin' (killingMatrix2 D.L ℝ) T).toContinuousLinearMap, fun _ => (toBilin'_apply' _ _ _).symm⟩
  simp only [bounded_generated_field_properties, hf] at ht hMem
  have cl : IsClosed (D.subspaceSlice U y) := (hermitianDomain_complexModel_eq_image D.mem).2.inter
    ((project2 U).closed_of_finiteDimensional.preimage (continuous_sub_right y))
  have hyMem : y ∈ Metric.closedBall 0 (-f y) ∩ D.subspaceSlice U y := ⟨mem_closedBall_zero_iff.2 (ht y h.1), h.1, by simp⟩
  obtain ⟨z, ⟨-, hz⟩, hzMax⟩ := ((isCompact_closedBall 0 (-f y)).inter_right cl).exists_isMaxOn ⟨y, hyMem⟩ f.continuous.continuousOn
  have nz := compatible_of_mem_slice h hz
  replace hzMax : ∀ x ∈ D.subspaceSlice U z, f x ≤ f z := fun x m => by
    by_cases b : ‖x‖ ≤ -f y
    · exact hzMax ⟨mem_closedBall_zero_iff.2 b, m.1, by simpa using add_mem m.2 hz.2⟩
    · exact (neg_le_neg_iff.1 ((not_le.1 b).le.trans (ht x m.1))).trans (hzMax hyMem)
  refine ⟨z, hz, (pj.2 t).1, fun a ha e => ?_⟩
  have sU := cast_mem_realSpan (pj.2 t).1
  replace e := (ad_cast_mulVec_cast (L := D.L) _ _).trans ((congrArg countable_algebraicClosure_rat e).trans (funext fun _ => Rat.cast_zero : countable_algebraicClosure_rat 0 = 0))
  generalize countable_algebraicClosure_rat (matrixCentralizer (v *ᵥ t)) = s at hMem sU e
  have hAdZero : ad D.L ℝ z *ᵥ s = 0 := killing_nondegenerate_on_real_span nz _ (ad_mulVec_mem_of_generators nz.2.2 s sU) fun Y m => by
    obtain ⟨F, hFSpec, hFEq⟩ := hasStrictFDerivAt_exp_action (adLinear D.L ℝ) 0 z
    have d1 : HasDerivAt (fun r : ℝ => r • Y) Y 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
    have d2 := (f.hasFDerivAt.comp _ hFEq.hasFDerivAt).comp_hasDerivAt_of_eq 0 d1 (zero_smul ℝ Y).symm
    have := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun r => by
      simpa only [Function.comp, ← ad_eq_ad_linear, zero_smul, ad_zero, zero_mulVec, add_zero, NormedSpace.exp_zero, one_mulVec] using
        hzMax _ (exp_mem_orbit nz ((project2 U).smul_mem r m))) d2
    rw [ContinuousLinearMap.comp_apply, hFSpec, zero_mulVec, zero_add, ← ad_eq_ad_linear] at this
    rw [killing_ad_mulVec_left, ad_mul_vec_antisymm, mulVec_neg, dotProduct_neg, neg_neg, ← hMem _ (ad_mulVec_mem_realSpan nz m), this, mul_zero]
  have bs : ad D.L ℝ (ad D.L ℝ z *ᵥ countable_algebraicClosure_rat a) *ᵥ s = 0 := by
    rw [ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e, hAdZero, mulVec_zero, mulVec_zero, sub_zero]
  refine eventual_domain_and_chart_bounds (mem_periods_of_mem_domain hz.1) (isOdd_ad_self (mem_periods_of_mem_domain hz.1) _) (B := -f z) fun r => ?_
  have m := exp_mem_orbit nz ((project2 U).smul_mem r (nz.2.2 a ha))
  have k : ∀ w, ad D.L ℝ (r • ad D.L ℝ z *ᵥ countable_algebraicClosure_rat a) *ᵥ w ∈ LinearMap.ker (toBilin' (killingMatrix2 D.L ℝ) s) := fun w =>
    (toBilin'_apply' _ _ _).trans (by rw [← neg_eq_zero, ← killing_ad_mulVec_left, ad_smul, smul_mulVec, bs, smul_zero, zero_dotProduct])
  have := (hMem _ m.2).trans ((toBilin'_apply' _ _ _).symm.trans (exp_sub_mem (fun w _ => k w) (k z)))
  rw [mul_eq_zero, map_sub, sub_eq_zero] at this
  exact (ht _ m.1).trans_eq (congrArg _ (this.resolve_left (Nat.cast_ne_zero.2 pj.1.ne')))

end PureShimura2.LinearGroup.DomainOrbitGeometry
