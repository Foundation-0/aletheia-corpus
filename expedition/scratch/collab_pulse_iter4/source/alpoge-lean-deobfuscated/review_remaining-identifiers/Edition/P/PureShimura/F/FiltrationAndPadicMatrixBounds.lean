/- Reading edition
Proves monotonicity and bracket compatibility of the weight filtration, exponential shifts
within it, and that every p-adic matrix group element is bounded by some prime power.
-/

import P.PureShimura.P.PadicNilpotentExponentialsAndWeights

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.NilpotentWeightDecomposition
open Matrix Finset PureShimura2.L CellAssignment ModularImageIndex
section
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {h y z : Vec2 n K} {g : GL (Fin n) K} {i j : ℤ}
theorem lowerFiltration_mono (o : i ≤ j) : lo L h i ≤ lo L h j := iSup₂_le fun _ p _ => mem_lowerFilt_of_weight_le (p.trans o)
theorem ad_mem_lowerFiltration_add (p : y ∈ lo L h i) (q : z ∈ lo L h j) : ad L K y *ᵥ z ∈ lo L h (i + j) :=
  weightSup_induction (ad L K · *ᵥ z ∈ _) (by simp [ad_zero]) (fun x y p q => by rw [ad_add, add_mulVec]; exact add_mem p q) (fun _ a y p =>
    weightSup_induction (ad L K y *ᵥ · ∈ _) (by simp) (fun x z p q => mulVec_add (ad L K y) x z ▸ add_mem p q)
      (fun _ b _ q => mem_lowerFilt_of_weight_le (add_le_add a b) (ad_mem_weightSpace_add p q)) q) p
theorem exp_sub_mem_lowerFiltration [CharZero K] (e : ExponentVector L y g) (p : y ∈ lo L h j) (o : j ≤ 0) (q : z ∈ lo L h i) : g.1 *ᵥ z - z ∈ lo L h (j + i) := by
  have k : ∀ w ∈ lo L h (j + i), ad L K y *ᵥ w ∈ lo L h (j + i) := fun w m => lowerFiltration_mono (by omega) (ad_mem_lowerFiltration_add p m)
  simpa [sub_add] using add_mem (exp_mulVec_sub_mem e _ k (k _ (ad_mem_lowerFiltration_add p q))) (ad_mem_lowerFiltration_add p q)
end
theorem exists_prime_pow_bound {n l : ℕ} [Fact l.Prime] (g : padicGL n l) : ∃ i : ℕ, Control (padicVal l) (l ^ i) g := by
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt ‖fun i j => (g.1 i j, g⁻¹.1 i j)‖ (Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt : (1 : ℝ) < l)
  have k := fun i j => ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => (g.1 i j, g⁻¹.1 i j)) i)).trans hi.le
  exact ⟨i, fun i j => (norm_fst_le _).trans (k i j), fun i j => (norm_snd_le _).trans (k i j)⟩

set_option maxHeartbeats 800000 in
theorem degree_closure_realization (hCompat69 : NilpotentExpEstimates) (intervalGrading : GoodReductionBound2) (left_independent_input_proof : PadicCosetCountBound) : BoundedProjectorRealization := by
  intro c
  obtain ⟨hGradeFst, hSpec52⟩ := exists_level_constant hCompat69 c
  obtain ⟨_, hGradeStep⟩ := exists_bounded_weight_projectors intervalGrading c
  obtain ⟨gradingExponent, intervalGrading⟩ := intervalGrading c
  refine ⟨0, fun C _ => ⟨hGradeFst + 3 + 2 * gradingExponent, fun n L l _ a β B δ w t d hB u ⟨sl, _, hu, hs⟩ => ?_⟩⟩
  obtain ⟨auxiliaryData, hSpec52⟩ := hSpec52 d.ok.1
  obtain ⟨π, p1, p2⟩ := hGradeStep d
  obtain ⟨-, -, hTypeCondition, hTypeSpec, m, hm⟩ := d.ty.1.two hB
  have hInvMulWeight : ∀ {i y}, y ∈ wt L d.x i → t⁻¹.1 *ᵥ y = _ := fun m => (congrArg (·⁻¹.1 *ᵥ _) (d.tt.2.1 hB)).trans (inv_torus_mulVec_weight d m)
  have hTransformSpec := mem_stabilizers_of_centralizer d d.tt.1.1 d.tt.1.2
  have l1 : (1 : ℝ) ≤ l := pow_one (l : ℝ) ▸ integerLogHeight 1
  have hFixedAdClosed : ∀ y y', d.e *ᵥ y = y → d.e *ᵥ y' = y' → d.e *ᵥ ad L _ y *ᵥ y' = ad L _ y *ᵥ y' := fun y y' p p' => by
    rw [mulVec_mulVec, ← (d.ty.1.main_of_bounds.2.2 y p).1, ← mulVec_mulVec, p']
  have hFixedLowWeight : ∀ y ∈ lo L d.h (-1), d.e *ᵥ y = y → y ∈ wt L d.h (-m) ∧ (m = 0 → y = 0) := fun y p q => q ▸
    weightSup_induction (fun y => d.e *ᵥ y ∈ wt L d.h (-m) ∧ (m = 0 → d.e *ᵥ y = 0)) (by simp) (fun x y p q => mulVec_add d.e x y ▸
      ⟨add_mem p.1 q.1, fun o => by rw [p.2 o, q.2 o, add_zero]⟩) (fun j o y p => by
        by_cases z : d.e *ᵥ y = 0
        · exact ⟨z ▸ zero_mem _, fun _ => z⟩
        have k := mulVec_mem_weightSpace_of_intertwine (d.ty.1.main_of_bounds.2.2 _ d.ty.1.mem.1).1.symm p
        obtain rfl := (hm _ j (by rw [mulVec_mulVec, d.ty.1.main_of_bounds.1]) k z).resolve_left (by omega)
        rw [abs_of_neg (by omega), neg_neg]
        exact ⟨k, by omega⟩) p
  have hFixedLowAdZero : ∀ y ∈ lo L d.h (-1), ∀ y' ∈ lo L d.h (-1), d.e *ᵥ y = y → d.e *ᵥ y' = y' → ad L _ y *ᵥ y' = 0 := fun y p y' p' q q' =>
    by_contra fun z => z (by
      rw [(hFixedLowWeight y' p' q').2 ((hm _ _ (hFixedAdClosed y y' q q') (ad_mem_weightSpace_add (hFixedLowWeight y p q).1 (hFixedLowWeight y' p' q').1) z).elim (by omega) fun o => by
        rcases abs_cases (-m + -m) with k | k <;> omega), mulVec_zero])
  obtain ⟨y, hyMem15, y2, hTag2, hYRelatesU⟩ : ∃ y ∈ lo L d.h (-1), d.e *ᵥ y = y ∧ logT (padicVal l) 1 y ∧ ExponentVector L y u := hu ▸
    List.prod_induction (fun u => ∃ y ∈ lo L d.h (-1), d.e *ᵥ y = y ∧ logT (padicVal l) 1 y ∧ ExponentVector L y u)
      (fun _ _ ⟨y, a1, a2, a3, hYRelation⟩ ⟨y', hOtherMemLow, hOtherFixed, hOtherAddProperty, hOtherRelation⟩ => ⟨_, add_mem a1 hOtherMemLow, by rw [mulVec_add, a2, hOtherFixed], a3.add hOtherAddProperty,
        exponentVector_add hYRelation hOtherRelation (hFixedLowAdZero y a1 y' hOtherMemLow a2 hOtherFixed)⟩) ⟨0, zero_mem _, mulVec_zero _, fun _ => by simp, exponentVector_zero⟩ fun g q => by
      obtain ⟨_, ⟨⟨y, rfl⟩, hyMem15⟩, y2, hTag2⟩ := hs g q
      exact ⟨_, neg_neg d.h ▸ hyMem15, (mulVec_mulVec y d.e d.e).trans (congrArg (· *ᵥ y) d.ty.1.main_of_bounds.1),
        bounded_mono242 y2 (inv_le_one_of_one_le₀ (integerLogHeight _)), hTag2⟩
  have st : ∀ s, s ∈ MulAction.stabilizer (padicGL n l) (↑(u * t) : padicGL n l ⧸ d.K') ↔ (u * t)⁻¹ * (s * (u * t)) ∈ d.K' := fun s =>
    eq_comm.trans QuotientGroup.eq
  intro S
  have rowSchedule : ∀ s ∈ S, Control (padicVal l) (l ^ (2 * gradingExponent * β)) (t⁻¹ * s * t) := by
    choose ρ _ r2 hPowLe45 using fun k => intervalGrading _ L _ _ _ d.ok.1 d.h d.ty.1.isBounded_iff2.1 (d.rowSchedule.1 _ (by simp)) {k}
    have û := auxiliaryData y u t d.tt.1.1 hYRelatesU
    have ŷ := mulVec_mem_lowerFilt_of_intertwine (commute_ad_of_fixes (inv_mem d.tt.1.1) (inv_mem hTransformSpec.1)) hyMem15
    obtain ⟨X, hX⟩ := exists_exp_oneParameter û.1
    have hXNegOne := (hX (0 - 1)).1
    rw [← (hX 0).2, exponent_unique (hX 0).1 (g' := 1) (by rw [zero_smul]; exact exponentVector_zero), exponent_unique (hX 1).1 (g' := t⁻¹ * u * t) (by rwa [one_smul]), mul_one] at hXNegOne
    have : ∀ s ∈ S, RationalPeriodMap (padicVal l) (l ^ (2 * gradingExponent * β)) (t⁻¹ * s * t).1 := fun s k i j => by
      have f := commute_ad_of_fixes (mul_mem (mul_mem (inv_mem d.tt.1.1) k.1.1) d.tt.1.1)
        (mul_mem (mul_mem (inv_mem hTransformSpec.1) (mem_stabilizers_of_centralizer d k.1.1 k.1.2).1) hTransformSpec.1)
      rw [show (t⁻¹ * s * t).1 = ∑ i ∈ Icc (-c : ℤ) c, ρ i * ((u * t)⁻¹ * (s * (u * t))).1 * ρ i from exists_scaled_trace_projection d.ty.1.isBounded_iff2.1 fun i o v p => by
        have q := mulVec_mem_lowerFilt_of_intertwine f (exp_sub_mem_lowerFiltration û ŷ (by omega) (mem_lowerFilt_of_weight_le le_rfl p))
        have q' := add_mem (exp_sub_mem_lowerFiltration hXNegOne (Submodule.smul_mem _ _ ŷ) (by omega) (add_mem (lowerFiltration_mono (by omega) q)
          (mem_lowerFilt_of_weight_le le_rfl (mulVec_mem_weightSpace_of_intertwine f p)))) q
        rw [mulVec_sub, sub_add_cancel, sub_add_sub_cancel] at q'
        have := weightSup_induction (ρ i *ᵥ · = 0) (mulVec_zero _) (fun x y p q => by rw [mulVec_add, p, q, add_zero])
          (fun j o y p => (hPowLe45 i j y p).2 (by rintro rfl; omega)) q'
        rw [mulVec_sub, (hPowLe45 i i _ (mulVec_mem_weightSpace_of_intertwine f p)).1 rfl, sub_eq_zero] at this
        rw [sum_mulVec, sum_eq_single i (fun k _ o => by rw [← mulVec_mulVec, (hPowLe45 k i v p).2 o.symm, mulVec_zero])
          fun k => (k (mem_Icc.2 o)).elim, ← mulVec_mulVec, (hPowLe45 i i v p).1 rfl, ← this, ← mulVec_mulVec, mulVec_mulVec v,
          mulVec_mulVec v, ← Units.val_mul, ← Units.val_mul]
        congr 3
        group, Matrix.sum_apply]
      exact nu_sum_le _ (by positivity) fun q _ => (((r2 q).mul ((st s).1 k.2).1.2.1.1 (by positivity) one_pos.le).mul (r2 q)
        (by positivity) (by positivity) i j).trans_eq (by ring)
    exact fun s k => ⟨this s k, by simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using this _ (inv_mem k)⟩
  refine ⟨?_, fun s k => LiftedCellExistence.isLinearApproach_mono2 (rowSchedule s k) (pow_le_pow_of_le4 (Nat.mul_le_mul_right _ (by omega)))⟩
  obtain ⟨s, j₀, e1, e2⟩ := exists_normalized_scaling2 (padicVal l) (y := d.F) fun z => d.ty.1.mem.2.2.2.2.2 (by
    have := mem_weightSpace_iff2.1 (d.ty.1.two hB).2.1
    rw [← hTypeSpec, z, mulVec_zero, ad_zero, zero_mulVec] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (by norm_num))
  have hFixSmulF : d.e *ᵥ s • d.F = s • d.F := by rw [mulVec_smul, d.ty.1.mem.2.2.1]
  have hSmulMemWtZero := (wt L d.h 0).smul_mem s d.ty.1.isBounded_iff2.2.2.2.2
  replace hTypeCondition := (wt L d.x (-2)).smul_mem s hTypeCondition
  generalize s • d.F = F at e1 e2 hFixSmulF hSmulMemWtZero hTypeCondition
  obtain ⟨X, hX⟩ := exists_exp_oneParameter (ad_nilpotent_of_nonzero_weight d.ty.1.isBounded_iff2.2.1 hTypeCondition (by omega))
  have hAdFMemWtNegOne : ad L _ F *ᵥ y ∈ wt L d.x (-1) := by
    rw [← one_mulVec y, ← p1, sum_mulVec, mulVec_sum]
    refine sum_mem fun k _ => ?_
    by_cases z : ad L _ F *ᵥ π k *ᵥ y = 0
    · exact z ▸ zero_mem _
    obtain ⟨r1, r2, hPowLe45⟩ := (p2 k).2 y
    have m0 : -m ≠ 0 := fun o => z (by rw [(hFixedLowWeight y hyMem15 y2).2 (by omega), mulVec_zero, mulVec_zero])
    have q := abs_le.1 (d.ty.1.binaryValuation _ _ _ (r2 y2) (hPowLe45 _ (hFixedLowWeight y hyMem15 y2).1) r1 (fun o => z (by rw [o, mulVec_zero])) m0).1
    have q' := abs_le.1 (d.ty.1.binaryValuation _ _ _ (hFixedAdClosed _ _ hFixSmulF (r2 y2)) (ad_mem_weightSpace_add hSmulMemWtZero (hPowLe45 _ (hFixedLowWeight y hyMem15 y2).1)) (ad_mem_weightSpace_add hTypeCondition r1) z (by omega)).1
    exact (show -2 + k = -1 by omega) ▸ ad_mem_weightSpace_add hTypeCondition r1
  obtain ⟨Y, hY⟩ := exists_exp_oneParameter (ad_nilpotent_of_nonzero_weight d.ty.1.isBounded_iff2.2.1 hAdFMemWtNegOne (by omega))
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (l : ℚ_[l]) ^ ((hGradeFst * β + β : ℕ) - a : ℤ) := ⟨_, rfl⟩
  have hCastLNeZero : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hNegWeightStep : ∀ (j : ℕ) (k : ℤ) z g, k ≤ -1 → z ∈ wt L d.x k → d.e *ᵥ z = z → logT (padicVal l) 1 z → ExponentVector L ((j * σ) • z) g →
      t⁻¹ * g * t ∈ d.K' := fun j k z g o p q r e => by
    have := hLower8 d le_rfl (hSpec52 _ _ β (auxiliaryData _ g t d.tt.1.1 e) (by
      rw [mulVec_smul, hInvMulWeight p, smul_smul, hσ, mul_assoc, ← zpow_add₀ hCastLNeZero, ← mul_one (_⁻¹ : ℝ)]
      refine bounded_smul2 ?_ r
      rw [map_mul, padicVal_zpow, ← zpow_natCast, ← _root_.zpow_neg]
      exact (mul_le_of_le_one_left (by positivity) (val_natCast_le_one3 _ j)).trans (zpow_le_zpow_right₀ l1 (by nlinarith))))
    exact ⟨this, mem_filtered_of_congruence_fixed (norm_nonneg _) this (mul_mem (mul_mem (inv_mem hTransformSpec.2) (exponent_mem_centralizers d e (by rw [mulVec_smul, q])).2.2.1) hTransformSpec.2)⟩
  have PureShimura2 : ∀ j : ℕ, X (j * σ) ∈ S := fun j => by
    have e := (hX (j * σ)).1
    have k := auxiliaryData y u _ (inv_mem (mem_lieGroup_of_exponent e)) hYRelatesU
    rw [inv_inv, exp_mulVec_of_ad_sq_zero e (by
      rw [ad_smul, smul_mulVec, smul_mulVec, mulVec_smul, eq_zero_of_large_weight d.ty.1.isBounded_iff2.2.1 (ad_mem_weightSpace_add hTypeCondition hAdFMemWtNegOne) (by norm_num), smul_zero, smul_zero]),
      ad_smul, smul_mulVec] at k
    have := exponent_unique k (exponentVector_add hYRelatesU (hY (j * σ)).1 (by
      rw [mulVec_smul, hFixedLowAdZero y hyMem15 _ (zero_add (-1 : ℤ) ▸ ad_mem_lowerFiltration_add (mem_lowerFilt_of_weight_le le_rfl hSmulMemWtZero) hyMem15) y2 (hFixedAdClosed _ _ hFixSmulF y2), smul_zero]))
    refine ⟨⟨mem_lieGroup_of_exponent e, ((exponent_mem_centralizers d e (by rw [mulVec_smul, hFixSmulF])).2.2.2 (Submodule.smul_mem _ _ hSmulMemWtZero)).2⟩, (st _).2 ?_⟩
    rw [← mul_assoc (X _), mul_inv_eq_iff_eq_mul.1 this]
    simpa [mul_assoc] using mul_mem (hNegWeightStep j _ _ _ le_rfl hAdFMemWtNegOne (hFixedAdClosed _ _ hFixSmulF y2) (one_mul (1 : ℝ) ▸ (matBound_ad _ L one_pos.le e2).mul_vec_eq_of_cm_fixed_torsion hTag2
      one_pos.le one_pos.le) (hY _).1) (hNegWeightStep j _ _ _ (by omega) hTypeCondition hFixSmulF e2 e)
  obtain ⟨i, hi⟩ := exists_prime_pow_bound t
  obtain ⟨T, -, hT⟩ := left_independent_input_proof _ L l (i + 2 * gradingExponent * β + i) β
  have : Finite (S ⧸ (ProductExpansionNormBounds L l).subgroupOf S) := (Subgroup.index_ne_zero_iff_finite).1 (stepIndex S.subtype (ProductExpansionNormBounds L l) T fun s => (hT s s.2.1.1 (by
    have := mul26 (mul26 hi (rowSchedule s s.2) (by positivity) (by positivity)) ⟨hi.2, hi.1⟩ (by positivity) (by positivity)
    rwa [← pow_add, ← pow_add, show t * (t⁻¹ * s * t) * t⁻¹ = s by group] at this)).imp fun _ k => ⟨k.1, hLower8 d le_rfl k.2⟩).1
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective (fun j : Fin (l ^ (a - (hGradeFst + 3 + 2 * gradingExponent) * β)) =>
    ((⟨_, PureShimura2 j⟩ : S) : S ⧸ (ProductExpansionNormBounds L l).subgroupOf S)) fun j' j e => Fin.ext (eq_of_padic_close j.2 j'.2 (p := (hGradeFst + 3) * β)
      (Nat.mul_le_mul_right _ (by omega)) ?_).symm))
  · rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (by omega)
  have k : (X ((j' : ℕ) * σ))⁻¹ * X ((j : ℕ) * σ) ∈ ProductExpansionNormBounds L l :=
    Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq (s := (ProductExpansionNormBounds L l).subgroupOf S) (a := ⟨_, PureShimura2 j'⟩) (b := ⟨_, PureShimura2 j⟩)).1 e)
  have hAtX := d.rowSchedule.1 d.x (by simp)
  have hAdSmulFOnX : ∀ r : ℚ_[l], ad L _ (r • F) *ᵥ d.x = (r * (2 : ℕ)) • F := fun r => by
    rw [ad_smul, smul_mulVec, ad_mul_vec_antisymm, mem_weightSpace_iff2.1 hTypeCondition, ← neg_smul, smul_smul]; norm_num
  rw [(hX _).2] at k
  have := (bounded_neg9 hAtX).add (one_mul ((l : ℝ) ^ β) ▸ ((mem_width_iff (norm_nonneg _)).1 k).2.1.1.mul_vec_eq_of_cm_fixed_torsion hAtX one_pos.le (by positivity)) j₀
  rw [exp_mulVec_of_ad_sq_zero (hX _).1 (by rw [hAdSmulFOnX, ad_smul, smul_mulVec, mulVec_smul, ad_mulVec_self, smul_zero, smul_zero]), neg_add_cancel_left, hAdSmulFOnX,
    Pi.smul_apply, e1, smul_eq_mul, mul_one, ← sub_mul, map_mul, map_mul, hσ, padicVal_zpow, neg_sub, zpow_sub₀ (one_pos.trans_le l1).ne',
    zpow_natCast, zpow_natCast] at this
  have p : ∀ k, (0 : ℝ) < l ^ k := fun k => one_pos.trans_le (integerLogHeight k)
  have := (mul_le_mul_of_nonneg_left (inv_pow_le_norm_of_dvd_factorial d (k := 2) (by omega) 2 ⟨1, rfl⟩) (mul_nonneg ((padicVal l).ν.nonneg _)
    (div_pos (p _) (p _)).le)).trans this
  rw [mul_inv_le_iff₀ (p _), ← mul_div_assoc, div_le_iff₀ (p _), ← pow_add, ← pow_add] at this
  exact this.trans (pow_le_pow_of_le4 (by linarith))

end PureShimura2.PadicLevelBounds.NilpotentWeightDecomposition
