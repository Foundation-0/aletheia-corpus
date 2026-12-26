/- Reading edition
Defines a subspace cut out by the sum of coroots whose digit growth under ψ is large, and
proves it is ad-stable, projected by a graded idempotent, and Killing-orthogonal to
suitable elements.
-/

import P.PureShimura.M.MaxValuationNormAndRootPairings

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.IntegralBoundedRelation
open Matrix Finset Instances3 ShiftedBaseIndex
open L (harm ad_mul_vec_antisymm ad_smul killing_symm)
open LinearMap (range)
variable {n n' : ℕ} {L : LieLattice2 n} (L' : LieLattice2 n') {K : Type} [Field K] (v : Val K) {T Q : Submodule K (Vec2 n K)} (R : RootDecomposition L T)
  (e : SquareMatrix n K) (ψ : Matrix (Fin n') (Fin n) K) (B S : ℝ) {x y : Vec2 n K} {k : Fin R.m} {s : ℝ} {g : GL (Fin n) K}

structure FrameworkConditions : Prop where
  hy : PointCountHypotheses R e
  hOrderAux : ψ * e = ψ ∧ ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ
  hNormSmul : R.BoundedRepresentation v e ψ B ∧ R.BoundedRepresentation v e e B ∧ R.TaggedIndex v ψ B ∧ ∀ k, RationalPeriodMap v B (R.π k)
  nu : 1 ≤ B ∧ B < S ∧ 1 ≤ B * v.ν 2
  gp : ∀ k, S * digitIndex v (R.z k) < digitIndex v (ψ *ᵥ R.z k) → S ^ 3 * digitIndex v (R.z k) ≤ digitIndex v (ψ *ᵥ R.z k)
open Classical in
def U : Finset (Fin R.m) := univ.filter fun k => S * digitIndex v (R.z k) < digitIndex v (ψ *ᵥ R.z k)
def corootSum : Vec2 n K := ∑ β ∈ U v R ψ S, R.c β
def P : Submodule K (Vec2 n K) := range e.mulVecLin ⊓ lo L (corootSum v R ψ S) 0
variable {L' v R e ψ B S}
theorem mem_dominantRoots_iff : k ∈ U v R ψ S ↔ S * digitIndex v (R.z k) < digitIndex v (ψ *ᵥ R.z k) := by simp [U]
theorem hSumMem14 : corootSum v R ψ S ∈ T := sum_mem fun β _ => coroot_mem R β
theorem alpha_corootSum (k : Fin R.m) : R.α k (corootSum v R ψ S) = (∑ β ∈ U v R ψ S, R.A β k : ℤ) := by simp only [corootSum, map_sum, alpha_coroot, Int.cast_sum]
theorem corootSum_bounded : residualTerm2 L (n * n) (corootSum v R ψ S) := (isBounded_iff2 R hSumMem14).2 fun k => ⟨_, (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (n : ℤ)
  fun β _ => ((R.co β).2.2 k).2).trans (by
    rw [nsmul_eq_mul]; push_cast; gcongr; exact (card_le_univ _).trans ((Fintype.card_fin _).trans_le (ShiftedBaseIndex.card R)))), alpha_corootSum k⟩
theorem hSetCond (h : Condition L e) : y ∈ range e.mulVecLin ↔ e *ᵥ y = y :=
  ⟨fun ⟨x, m⟩ => by rw [← m, mulVecLin_apply, mulVec_mulVec, h.1], fun m => ⟨y, m⟩⟩
theorem ad_preserves_range_and_parabolic (h : Condition L e) (a : x ∈ P v R e ψ S) : (∀ w ∈ range e.mulVecLin, ad L K x *ᵥ w ∈ range e.mulVecLin) ∧
    ∀ w ∈ P v R e ψ S, ad L K x *ᵥ w ∈ P v R e ψ S :=
  have := fun w m => (hSetCond h).2 (monoElt (y := w) h ((hSetCond h).1 a.1) ((hSetCond h).1 m))
  ⟨this, fun w m => ⟨this w m.1, ad_lo_zero_preserves_lo a.2 m.2⟩⟩
variable [CharZero K]
theorem is_galois_of_algebraic_alg_closed (σ : K ≃+* K) (i : ∀ x, v.ν (σ x) = v.ν x) (p : ψ.map σ = ψ) (t : ∀ s, σ ∘ s ∈ T ↔ s ∈ T) :
    σ ∘ corootSum v R ψ S = corootSum v R ψ S := by
  have b : ∀ x y, σ ∘ (ad L K x *ᵥ y) = ad L K (σ ∘ x) *ᵥ (σ ∘ y) := fun x y => by rw [comp_mulVec_eq_map_mulVec, ad_map_eq_ad_comp]
  have u : ∀ s ∈ T, ∃ s' ∈ T, s = σ ∘ s' := fun s m =>
    have : s = σ ∘ σ.symm ∘ s := funext fun k => by simp
    ⟨_, (t _).1 (this ▸ m), this⟩
  have a : ∀ k, ∀ s ∈ T, ad L K (σ ∘ s) *ᵥ (σ ∘ R.z k) = σ (R.α k s) • (σ ∘ R.z k) := fun k s m => by
    rw [← b, ((R.norm_charpoly_root_le s m).2 k).1, CellAssignment.comp_smul4]
  have o : ∀ k, σ ∘ R.z k ≠ 0 := fun k z => (R.consequence_of_common_and_shared k).1 (CellAssignment.comp_injective4 σ (z.trans (CellAssignment.valuation_pointX_nonneg_of_torsion σ).symm))
  choose τ l w using fun k => (mem_toral_or_eq_smul_root R (y := σ ∘ R.z k) fun s m => let ⟨s', m', q⟩ := u s m; ⟨_, q ▸ a k s' m'⟩).resolve_left
    fun m => (R.consequence_of_common_and_shared k).1 ((R.consequence_of_common_and_shared k).2.1.symm.trans ((R.consequence_of_common_and_shared k).2.2.2 _ ((t _).1 m)))
  have c : ∀ k, ∀ s ∈ T, R.α (τ k) (σ ∘ s) = σ (R.α k s) := fun k s m => smul_left_injective K (o k) (show _ • _ = _ • _ by
    rw [← a k s m, ← w, mulVec_smul, ((R.norm_charpoly_root_le _ ((t s).2 m)).2 _).1, smul_comm])
  have m : ∀ {n} (y : Vec2 n K), digitIndex v (σ ∘ y) = digitIndex v y := fun y => iSup_congr fun k => i _
  rw [show σ ∘ corootSum v R ψ S = ∑ β ∈ U v R ψ S, σ ∘ R.c β from funext fun k => by simp [corootSum]]
  refine sum_bijective τ (Finite.injective_iff_bijective.1 fun j k q => R.inj _ _ fun s m => σ.injective (by
    rw [← c j s m, q, c k s m])) (fun k => ?_) fun k _ => ?_
  · rw [mem_dominantRoots_iff, mem_dominantRoots_iff, ← m, ← m (ψ *ᵥ R.z k), comp_mulVec_eq_map_mulVec, p, ← w, mulVec_smul, digitIndex_smul, digitIndex_smul, mul_left_comm,
      mul_lt_mul_iff_right₀ (v.ν.pos fun z => o k (by rw [← w, z, zero_smul]))]
  · have q : σ ∘ R.c k = (l (R.conjIndex2 k) * l k) • R.c (τ k) := by
      rw [RootDecomposition.c, b, ← w, ← w, R.inj (τ (R.conjIndex2 k)) (R.conjIndex2 (τ k)) fun s m => by
        obtain ⟨s, m', rfl⟩ := u s m
        rw [c _ s m', ((R.norm_charpoly_root_le _ m).2 _).2, c k s m', ((R.norm_charpoly_root_le s m').2 k).2, map_neg], mulVec_smul, ad_smul, smul_mulVec, smul_smul, RootDecomposition.c]
    have := c k _ (coroot_mem R k)
    rw [q, map_smul, eq_zero_of_zsmul_eq_zero, eq_zero_of_zsmul_eq_zero, map_ofNat, smul_eq_mul, mul_eq_right₀ two_ne_zero] at this
    rw [q, this, one_smul]
variable (h : FrameworkConditions L' v R e ψ B S)
include h
theorem FrameworkConditions.mem_iff_cartan_sum_pos : (∀ k ∈ U v R ψ S, e *ᵥ R.z k = R.z k) ∧ ∀ k, e *ᵥ R.z k = R.z k → (k ∈ U v R ψ S ↔ 0 < ∑ β ∈ U v R ψ S, R.A β k) := by
  obtain ⟨hBOne, IntertwinerEntryBound, hNuRest⟩ := h.nu
  have S1 := hBOne.trans_lt IntertwinerEntryBound
  have a : ∀ k ∈ U v R ψ S, e *ᵥ R.z k = R.z k := fun k m => (h.hy.preservesToralSplit_of_structure.2 k).resolve_right fun z => (mem_dominantRoots_iff.1 m).not_ge (digitIndex_le2 (by
    rw [← h.hOrderAux.1, ← mulVec_mulVec, z, mulVec_zero]
    exact fun i => v.ν.map_zero.trans_le (mul_nonneg (by positivity) digitIndex_nonneg)) (mul_nonneg (by positivity) digitIndex_nonneg))
  refine ⟨a, fun k => h.hy.mem_iff_cartan_sum_pos (fun k m => ⟨a k m, fun m' => ?_⟩) fun β k δ w w' q b c d => ?_⟩
  · have p := (mul_le_mul (h.gp k (mem_dominantRoots_iff.1 m)) (mem_dominantRoots_iff.1 m').le (mul_nonneg (by positivity) digitIndex_nonneg) digitIndex_nonneg).trans
      (digitIndex_mul_le (h.hNormSmul.1.1 k (a k m)) (by positivity))
    have q := hNuRest.trans (mul_le_mul_of_nonneg_left (((congrArg v.ν (eq_zero_of_zsmul_eq_zero R k)).ge.trans (nu_alpha_le_digitIndex (coroot_mem R k) k)).trans max_valuation_ad_mulVec_le) (by positivity))
    have := mul_le_mul_of_nonneg_left q (show 0 ≤ S ^ 4 by positivity)
    have := mul_le_mul_of_nonneg_left p (show 0 ≤ B by positivity)
    have := pow_le_pow_right₀ S1.le (show 2 ≤ 4 by norm_num)
    nlinarith
  · obtain ⟨l, p, p'⟩ := h.hy.exists_ad_rootVector_eq_smul w q
    have a1 : v.ν l * digitIndex v (ψ *ᵥ R.z δ) ≤ S * digitIndex v (R.z β) * (S * digitIndex v (R.z k)) := by
      rw [← digitIndex_smul, ← mulVec_smul, ← p, ← w, mulVec_mulVec, h.hOrderAux.2, ← mulVec_mulVec, w]
      exact max_valuation_ad_mulVec_le.trans (mul_le_mul (not_lt.1 (mt mem_dominantRoots_iff.2 b)) (not_lt.1 (mt mem_dominantRoots_iff.2 c)) digitIndex_nonneg (mul_nonneg (by positivity) digitIndex_nonneg))
    have a2 : digitIndex v (R.z k) ≤ v.ν l * (digitIndex v (R.z (R.conjIndex2 β)) * digitIndex v (R.z δ)) := by
      rw [p', digitIndex_smul]; exact mul_le_mul_of_nonneg_left max_valuation_ad_mulVec_le (v.ν.nonneg l)
    have a3 := digitIndex_mul_le (h.hNormSmul.2.1.1 β w) (by positivity)
    rw [w, (h.hy.conjIndex2 β w).1] at a3
    have hPos53 : 0 < S ^ 2 * (v.ν l * digitIndex v (R.z δ)) := mul_pos (by positivity) (mul_pos (v.ν.pos fun z => (R.consequence_of_common_and_shared k).1 (by
      rw [p', z, zero_smul])) (digitIndex_pos (R.consequence_of_common_and_shared δ).1))
    have := mul_le_mul_of_nonneg_left (h.gp δ (mem_dominantRoots_iff.1 d)) (v.ν.nonneg l)
    have := mul_le_mul_of_nonneg_left a2 (mul_nonneg (sq_nonneg S) (digitIndex_nonneg (v := v) (y := R.z β)))
    have := mul_lt_mul_of_pos_left (a3.trans_lt IntertwinerEntryBound) hPos53
    nlinarith
theorem FrameworkConditions.alpha_mulVec_fixed : e *ᵥ corootSum v R ψ S = corootSum v R ψ S := by
  rw [corootSum, mulVec_sum]; exact sum_congr rfl fun β m => monoElt h.hy.scaleChain (h.mem_iff_cartan_sum_pos.1 β m) (h.hy.conjIndex2 β (h.mem_iff_cartan_sum_pos.1 β m)).1
theorem FrameworkConditions.projection_zero_of_neg_eigenvector (m : y ∈ P v R e ψ S) : ∀ k ∈ U v R ψ S, R.π k *ᵥ y = 0 := fun k w => by_contra fun o =>
  ((h.mem_iff_cartan_sum_pos.2 k (h.mem_iff_cartan_sum_pos.1 k w)).1 w).not_ge (root_value_le_of_proj_ne_zero hSumMem14 alpha_corootSum m.2 o)
theorem FrameworkConditions.blockProjectionMatrix : IsProjectionOnto (P v R e ψ S) (e - ∑ β ∈ U v R ψ S, R.π β) := ⟨fun y => mem_hom_iff_intertwines R ((P v R e ψ S).comap (mulVecLin _)) (by
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, sum_mulVec, sum_eq_zero (s := U v R ψ S)
      fun k _ => (R.consequence_of_common_and_shared k).2.2.2 _ (R.dec y).1, sub_zero]
    exact ⟨⟨_, rfl⟩, mem_lowerFilt_of_weight_le le_rfl (w0 R hSumMem14 (h.hy.preservesToralSplit_of_structure.1 _ (R.dec y).1))⟩) fun k _ => by
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, sum_mulVec]
    by_cases m : k ∈ U v R ψ S
    · rw [sum_eq_single_of_mem k m fun j _ q => (R.consequence_of_common_and_shared k).2.2.1 j q, (R.consequence_of_common_and_shared k).2.1, h.mem_iff_cartan_sum_pos.1 k m, sub_self]; exact zero_mem _
    rw [sum_eq_zero fun j q => (R.consequence_of_common_and_shared k).2.2.1 j fun z => m (z ▸ q), sub_zero]
    obtain w | w := h.hy.preservesToralSplit_of_structure.2 k <;> rw [w]
    exacts [⟨⟨_, w⟩, mem_lowerFilt_of_weight_le (not_lt.1 (mt (h.mem_iff_cartan_sum_pos.2 k w).2 m)) (eventual_combined_estimate R hSumMem14 (alpha_corootSum k))⟩, zero_mem _],
  fun y m => by rw [sub_mulVec, sum_mulVec, sum_eq_zero (h.projection_zero_of_neg_eigenvector m), sub_zero, (hSetCond h.hy.scaleChain).1 m.1]⟩
omit [CharZero K] in
theorem FrameworkConditions.low (m : ∀ k ∈ U v R ψ S, R.π k *ᵥ y = 0) (p : 0 ≤ s) (a : logT v s y) : logT v (S * (B * s)) (ψ *ᵥ y) := by
  obtain ⟨hBOne, IntertwinerEntryBound, -⟩ := h.nu
  have S1 := hBOne.trans_lt IntertwinerEntryBound
  have := h.hNormSmul.1.2 _ (R.dec y).1 (B * s) (by positivity) fun k _ => (nu_alpha_le_digitIndex (R.dec y).1 k).trans
    (digitIndex_le2 (bounded_sub_sum_projections h.hNormSmul.2.2.2 hBOne p a) (by positivity))
  rw [mulVec_mulVec, h.hOrderAux.1] at this
  rw [← sub_add_cancel y (∑ k, R.π k *ᵥ y), mulVec_add, mulVec_sum]
  refine (mono45 this (by gcongr)).add (bounded_finset_sum11 _ (by positivity) fun k _ => mono45 bounded_by_max_valuation ?_)
  by_cases w : k ∈ U v R ψ S
  · rw [m k w, mulVec_zero]; exact digitIndex_le2 (fun i => v.ν.map_zero.trans_le (by positivity)) (by positivity)
  have := digitIndex_le2 ((h.hNormSmul.2.2.2 k).mul_vec_eq_of_cm_fixed_torsion a (by positivity) p) (by positivity)
  obtain ⟨c, q⟩ := exists_proj_eq_smul_rootVector R k y
  rw [← q, digitIndex_smul] at this
  rw [← q, mulVec_smul, digitIndex_smul]
  exact (mul_le_mul_of_nonneg_left (not_lt.1 (mt mem_dominantRoots_iff.2 w)) (v.ν.nonneg c)).trans ((mul_left_comm _ _ _).trans_le (by gcongr))
theorem FrameworkConditions.isBoundedApproximation_and_finrank_le (l : Q ≤ range e.mulVecLin) (a : ∀ y ∈ Q, ∀ s, 0 ≤ s → logT v s y → logT v (S * (B * s)) (ψ *ᵥ y)) :
    IsBoundedApproximation v ((B / S) ^ 2) Q (lo L (corootSum v R ψ S) 0) ∧ Module.finrank K Q ≤ Module.finrank K (P v R e ψ S) := by
  obtain ⟨hBOne, IntertwinerEntryBound, -⟩ := h.nu
  have S1 := hBOne.trans_lt IntertwinerEntryBound
  have r : (B / S) ^ 2 < 1 := pow_lt_one₀ (by positivity) ((div_lt_one (by positivity)).2 IntertwinerEntryBound) two_ne_zero
  have b : ∀ y ∈ Q, ∀ s, 0 ≤ s → logT v s y → logT v ((B / S) ^ 2 * s) (y - (e - ∑ β ∈ U v R ψ S, R.π β) *ᵥ y) := fun y m s p q => by
    rw [sub_mulVec, (hSetCond h.hy.scaleChain).1 (l m), sub_sub_cancel, sum_mulVec]
    refine bounded_finset_sum11 _ (by positivity) fun k w => mono45 bounded_by_max_valuation (le_of_mul_le_mul_left ?_ (show 0 < S ^ 3 by positivity))
    have := digitIndex_le2 (h.hNormSmul.2.2.1 k y _ (by positivity) (a y m s p q)) (by positivity)
    obtain ⟨c, t⟩ := exists_proj_eq_smul_rootVector R k y
    rw [← t, mulVec_smul, digitIndex_smul] at this
    rw [← t, digitIndex_smul, mul_left_comm]
    exact ((mul_le_mul_of_nonneg_left (h.gp k (mem_dominantRoots_iff.1 w)) (v.ν.nonneg c)).trans this).trans_eq (by field_simp)
  refine ⟨fun y m s p q => ⟨_, (h.blockProjectionMatrix.1 y).2, ?_, b y m s p q⟩, LinearMap.finrank_le_finrank_of_injective
    (f := (mulVecLin _).restrict fun y _ => h.blockProjectionMatrix.1 y) ((injective_iff_map_eq_zero _).2 fun y z => Subtype.ext (by_contra fun o => ?_))⟩
  · simpa only [sub_sub_cancel] using sub8 q (mono45 (b y m s p q) (mul_le_of_le_one_left p r.le))
  · have := b y y.2 _ digitIndex_nonneg bounded_by_max_valuation
    rw [show _ *ᵥ y.1 = 0 from congrArg Subtype.val z, sub_zero] at this
    exact (mul_lt_of_lt_one_left (digitIndex_pos o) r).not_ge (digitIndex_le2 this (mul_nonneg (sq_nonneg _) digitIndex_nonneg))
theorem FrameworkConditions.corootSum_killing_invariant (m : k ∈ U v R ψ S) (a : x ∈ P v R e ψ S) : (∀ y ∈ P v R e ψ S, corootSum v R ψ S ⬝ᵥ killingMatrix2 L K *ᵥ ad L K x *ᵥ y = 0) ∧
    ∀ g ∈ subspaceStabilizer L (range e.mulVecLin), g ∈ subspaceStabilizer L (P v R e ψ S) → corootSum v R ψ S ⬝ᵥ killingMatrix2 L K *ᵥ g.1 *ᵥ x = corootSum v R ψ S ⬝ᵥ killingMatrix2 L K *ᵥ x := by
  have t : ∀ y, corootSum v R ψ S ⬝ᵥ killingMatrix2 L K *ᵥ y = killingPairing R k * ((ad L K y * e).trace - (ad L K y * (e - ∑ β ∈ U v R ψ S, R.π β)).trace) :=
    fun y => by
      rw [mul_sub (ad L K y), trace_sub, sub_sub_cancel, Finset.mul_sum, trace_sum, Finset.mul_sum, corootSum, sum_dotProduct]
      exact sum_congr rfl fun β w => by rw [coroot_pairing_eq_trace, h.hy.killingPairing (h.mem_iff_cartan_sum_pos.1 β w) (h.mem_iff_cartan_sum_pos.1 k m)]
  have j : IsProjectionOnto (range e.mulVecLin) e := ⟨fun y => ⟨y, rfl⟩, fun y => (hSetCond h.hy.scaleChain).1⟩
  have b := ad_preserves_range_and_parabolic h.hy.scaleChain a
  exact ⟨fun y w => by rw [t, j.monoElt b.1 (ad_preserves_range_and_parabolic h.hy.scaleChain w).1, h.blockProjectionMatrix.monoElt b.2 (ad_preserves_range_and_parabolic h.hy.scaleChain w).2, sub_self, mul_zero],
    fun g p q => by rw [t, t, j.powAct p b.1, h.blockProjectionMatrix.powAct q b.2]⟩
theorem FrameworkConditions.boundedCoannihilator (d : (killingMatrix2 L K).det ≠ 0) (m : y ∈ range e.mulVecLin) (a : ∀ x ∈ P v R e ψ S, y ⬝ᵥ killingMatrix2 L K *ᵥ x = 0) :
    y ∈ lo L (- -corootSum v R ψ S) (-1) := (neg_neg (corootSum v R ψ S)).symm ▸ traceOrthogonal d hSumMem14 alpha_corootSum fun x w => by
  rw [← (hSetCond h.hy.scaleChain).1 m, mulVec_mulVec, ← h.hy.scaleChain.2.1, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, killing_symm]
  exact a _ ⟨⟨x, rfl⟩, mulVec_mem_lo_of_intertwine (h.hy.scaleChain.2.2.1 _ h.alpha_mulVec_fixed).symm w⟩
theorem FrameworkConditions.htPos2 (m : y ∈ range e.mulVecLin) (a : ∀ x ∈ P v R e ψ S, ∀ w ∈ P v R e ψ S, y ⬝ᵥ killingMatrix2 L K *ᵥ ad L K x *ᵥ w = 0) :
    ∑ k, R.π k *ᵥ y ∈ range e.mulVecLin ∧ ∀ x ∈ P v R e ψ S, (∑ k, R.π k *ᵥ y) ⬝ᵥ killingMatrix2 L K *ᵥ x = 0 := by
  refine ⟨sum_mem fun k _ => ?_, fun x w => ?_⟩
  · obtain ⟨c, q⟩ := exists_proj_eq_smul_rootVector R k y
    by_cases o : R.π k *ᵥ y = 0
    · rw [o]; exact zero_mem _
    · rw [← q]; exact Submodule.smul_mem _ _ ⟨_, h.hy.mem_roots_map_of_eval_eq_zero ((hSetCond h.hy.scaleChain).1 m) o⟩
  rw [← (Function.Involutive.bijective (root_opposite_opposite R)).sum_comp, sum_dotProduct]
  refine sum_eq_zero fun k _ => (selectByKeyOrder k y x).trans ?_
  by_cases o : R.π k *ᵥ x = 0
  · rw [o, mulVec_zero, dotProduct_zero]
  obtain ⟨c, q⟩ := exists_proj_eq_smul_rootVector R k x
  have b := h.hy.mem_roots_map_of_eval_eq_zero ((hSetCond h.hy.scaleChain).1 w.1) o
  have := a (R.c k) ⟨⟨_, monoElt h.hy.scaleChain b (h.hy.conjIndex2 k b).1⟩, mem_lowerFilt_of_weight_le le_rfl (w0 R hSumMem14 (coroot_mem R k))⟩ _
    ⟨⟨_, b⟩, mem_lowerFilt_of_weight_le (root_value_le_of_proj_ne_zero hSumMem14 alpha_corootSum w.2 o) (eventual_combined_estimate R hSumMem14 (alpha_corootSum k))⟩
  rw [((R.norm_charpoly_root_le _ (coroot_mem R k)).2 k).1, eq_zero_of_zsmul_eq_zero, mulVec_smul, dotProduct_smul, smul_eq_zero] at this
  rw [← q, mulVec_smul, dotProduct_smul, this.resolve_left two_ne_zero, smul_zero]
omit h
theorem residues_mono {c : ℕ} {r r' : ℝ} (p : UniformResiduesBelowDepth L v c Q x r g) (l : r ≤ r') : UniformResiduesBelowDepth L v c Q x r' g :=
  let ⟨s, a, b, q⟩ := p; ⟨s, a, b, fun g m => let ⟨y, m, t, w⟩ := q g m; ⟨y, m, mono45 t l, w⟩⟩

set_option maxHeartbeats 600000 in
theorem main_of_structure_reduction (structProps : structureProperties) (hNormSmul : MainReduction3) (fa : hasModularRealizations) (un : UnipotentWordTranslation) (hReduce22 : NilpotentExpEstimates) : largeEntryWitnessStatement := by
  intro n n'
  obtain ⟨c₀, hNormSmul⟩ := hNormSmul n n'
  refine ⟨c₀ + n * n + 3 ^ (n + n + 1), fun c hc => ?_⟩
  have h3 := Nat.le_of_add_right_le hc
  replace hc := Nat.le_of_add_left_le hc
  obtain ⟨C₃, hNormSmul⟩ := hNormSmul c (by omega)
  obtain ⟨C₁, fa⟩ := fa c
  obtain ⟨C₂, un⟩ := un c
  obtain ⟨_, hReduce22⟩ := hReduce22 c
  refine ⟨(C₃ + 1) * ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1)), fun L L' K _ _ T T' R R' v b e e' ψ pd i j l => ?_⟩
  obtain ⟨baseConst, d, ok⟩ := b1 pd.ok.1
  replace ok := ok C₃
  have hbLePowSucc : b ≤ b ^ (C₃ + 1) := le_self_pow₀ baseConst C₃.succ_ne_zero
  have hbPowLeSucc : b ^ C₃ ≤ b ^ (C₃ + 1) := pow_le_pow_right₀ baseConst C₃.le_succ
  rw [pow_mul] at l ⊢
  generalize b ^ (C₃ + 1) = B at *
  have hBOne := baseConst.trans hbLePowSucc
  have hBPowMono : ∀ {k k'}, k ≤ k' → B ^ k ≤ B ^ k' := pow_le_pow_right₀ hBOne
  obtain ⟨s, s0, hs⟩ : ∃ s, 0 ≤ s ∧ s ^ 3 ^ (n + n + 1) = v.ν (ψ i j) :=
    ⟨_, by positivity, Real.rpow_inv_natCast_pow (v.ν.nonneg _) (by positivity)⟩
  have hBPowLtS : B ^ (C₁ + 2 * C₂ + 2) < s := lt_of_pow_lt_pow_left₀ _ s0 (by rwa [hs, ← pow_mul])
  have s1 := ((one_le_pow₀ hBOne).trans_lt hBPowLtS).le
  obtain ⟨k, kl, gp⟩ := exists_cube_gap (Sum.elim (fun k => digitIndex v (ψ *ᵥ R.z k) / digitIndex v (R.z k)) fun k => digitIndex v (ψ *ᵥ R'.z k) / digitIndex v (R'.z k)) s1
  have hPowLeNu : (s ^ 3 ^ k) ^ 3 ≤ v.ν (ψ i j) := by
    rw [← hs, ← pow_mul, ← pow_succ]
    have := ShiftedBaseIndex.card R; have := ShiftedBaseIndex.card R'
    simp only [Fintype.card_sum, Fintype.card_fin] at kl
    exact pow_le_pow_right₀ s1 (Nat.pow_le_pow_right three_pos (by omega))
  have hsLePow : s ≤ s ^ 3 ^ k := le_self_pow₀ s1 (by positivity)
  generalize s ^ 3 ^ k = S at *
  replace hBPowLtS := hBPowLtS.trans_le hsLePow
  have IntertwinerEntryBound : B < S := (le_self_pow₀ hBOne (by omega)).trans_lt hBPowLtS
  have S1 := hBOne.trans_lt IntertwinerEntryBound
  have scaleChain := pd.hOrderAux.1.1
  have G : ∀ T T' (R : RootDecomposition L T) (R' : RootDecomposition L T'), isChartPlace L' R v R' c b e e' ψ → (∀ k, S < digitIndex v (ψ *ᵥ R.z k) / digitIndex v (R.z k) →
      S ^ 3 ≤ digitIndex v (ψ *ᵥ R.z k) / digitIndex v (R.z k)) → FrameworkConditions L' v R e ψ B S := fun T T' R R' pd gp => by
    have hy := (structProps n n' L L' K T R e e' ψ d (b1 pd.ok.2).2.1 pd.hOrderAux.1 pd.hOrderAux.2.1).2.2
    have m : ∀ {m} (φ : Matrix (Fin m) (Fin n) K), R.BoundedRepresentation v e φ (b ^ C₃) → R.BoundedRepresentation v e φ B := fun φ a =>
      ⟨fun i w j k => (a.1 i w j k).trans hbPowLeSucc, fun s t r p q => mono45 (a.2 s t r p q) (by gcongr)⟩
    have := hNormSmul L L' K T T' R R' v b e e' ψ pd
    obtain ⟨x, q⟩ := Nat.dvd_factorial two_pos (show 2 ≤ 2 * c by have := ok.1; omega)
    refine ⟨⟨scaleChain, pd.hOrderAux.2.1, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩, ⟨pd.hOrderAux.1.2.2.1, pd.hOrderAux.1.2.2.2.2⟩,
      ⟨m ψ this.1, m e this.2.1, fun k y s p q => mono45 (pd.rowSchedule.2.2.2.2.1 k y s p q) (by gcongr),
        fun k => mono30 (pd.rowSchedule.2.2.1 k) hbLePowSucc⟩, ⟨hBOne, IntertwinerEntryBound, ok.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩,
      fun k a => (le_div_iff₀ (digitIndex_pos (R.consequence_of_common_and_shared k).1)).1 (gp k ((lt_div_iff₀ (digitIndex_pos (R.consequence_of_common_and_shared k).1)).2 a))⟩
    rw [q, Nat.cast_mul, mul_assoc, map_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (v.ν.nonneg _) (CellAssignment.nu_le_one_of_isIntegral2 ((isIntegral_natCast _).mul (.det fun _ _ => isIntegral_intCast _)))
  have h := G T T' R R' pd fun k => gp (.inl k)
  have h' := G T' T R' R ⟨pd.ok, ⟨pd.hOrderAux.1, pd.hOrderAux.2.2, pd.hOrderAux.2.1⟩, pd.rowSchedule.1, pd.rowSchedule.2.1, pd.rowSchedule.2.2.2.1, pd.rowSchedule.2.2.1, pd.rowSchedule.2.2.2.2.2,
    pd.rowSchedule.2.2.2.2.1⟩ fun k => gp (.inr k)
  have hVecSpec : residualTerm2 L c (corootSum v R ψ S) := CellAssignment.boundedWeights_mono corootSum_bounded (by omega)
  have la := mono45 ((hNormSmul L L' K T T' R R' v b e e' ψ pd).2.2 _ hSumMem14 hVecSpec) hbPowLeSucc
  have la' := mono45 la (le_self_pow₀ hBOne (Nat.succ_ne_zero 1))
  replace hReduce22 := (hReduce22 n L K v b pd.ok.1).1
  have sub : Lie.Sub L (range e.mulVecLin) := fun x p y q => (hSetCond scaleChain).2 (monoElt scaleChain ((hSetCond scaleChain).1 p) ((hSetCond scaleChain).1 q))
  have hMemRange := (hSetCond scaleChain).2 h.alpha_mulVec_fixed
  have r1 : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ S1
  have hLeInvS : B ^ C₁ * (B / S) ^ 2 ≤ S⁻¹ := by
    rw [div_pow, ← mul_div_assoc, ← pow_add, div_le_iff₀ (by positivity), pow_two, inv_mul_cancel_left₀ (by positivity)]
    exact (hBPowMono (by omega)).trans hBPowLtS.le
  have hUnPos := (un n L K v _ ((b1 ok).2.2 1) _ _ S⁻¹ hVecSpec la' sub hMemRange (by positivity) (r1.le.trans (one_le_pow₀ hBOne))).2
  have hUnNeg := (un n L K v _ ((b1 ok).2.2 1) _ _ _ (weightsBounded_neg hVecSpec) (fun k => (v.ν.map_neg _).trans_le (la' k)) sub (neg_mem hMemRange)
    (by positivity) le_rfl).1
  replace fa := fun Q => fa n L K v B ok _ _ _ (fun _ => Q) {0} hVecSpec la sub hMemRange (sq_nonneg _) (hLeInvS.trans_lt r1) rfl
  clear hNormSmul un G gp structProps
  obtain ⟨β, m⟩ : (U v R ψ S).Nonempty := by_contra fun o => by
    have := h.low (y := Pi.single j 1) (fun k m => (o ⟨k, m⟩).elim) one_pos.le (fun k => by rw [Pi.single_apply]; split_ifs <;> simp) i
    rw [mulVec_single_one, mul_one] at this
    exact (hPowLeNu.trans this).not_gt (by nlinarith [mul_pos (one_pos.trans S1) (one_pos.trans S1)])
  have w : ∀ u, UniformResiduesBelowDepth L v c (range e.mulVecLin) (corootSum v R ψ S) S⁻¹ u → ∀ y s, 0 ≤ s → logT v s y → logT v s (u.1 *ᵥ y) := fun u p y s q t => by
    simpa using ((mono30 (hUnPos u p).2.1 (mul_inv_le_one_of_le₀ ((pow_mul B _ _).ge.trans ((hBPowMono (by omega)).trans hBPowLtS.le))
      (by positivity))).add entryBound_one).mul_vec_eq_of_cm_fixed_torsion t one_pos.le q
  have key : ∀ Q ≤ range e.mulVecLin, (∀ x ∈ Q, ∀ y ∈ Q, ad L K x *ᵥ y ∈ Q) → (∀ y ∈ Q, ∀ s, 0 ≤ s → logT v s y →
      logT v (S * (B * s)) (ψ *ᵥ y)) → Module.finrank K (P v R e ψ S) ≤ Module.finrank K Q →
      ∃ u ∈ subspaceStabilizer L (range e.mulVecLin), (P v R e ψ S).map u.1.mulVecLin = Q ∧ logT v B (u.1 *ᵥ corootSum v R ψ S) ∧
        ∀ a' ∈ range e.mulVecLin, logT v (B * B) a' → (∀ y ∈ Q, (u.1 *ᵥ corootSum v R ψ S - a') ⬝ᵥ killingMatrix2 L K *ᵥ y = 0) →
        ∃ u u', UniformResiduesBelowDepth L v c (range e.mulVecLin) (corootSum v R ψ S) S⁻¹ u ∧ UniformResiduesBelowDepth L v c (range e.mulVecLin) (-corootSum v R ψ S)
          (B ^ ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1))) u' ∧ a' = (u * u').1 *ᵥ corootSum v R ψ S := fun Q a1 a2 a3 hPos53 => by
    obtain ⟨u, p, q⟩ := fa Q fun i z => by obtain rfl : i = 0 := z; exact ⟨a1, a2, (h.isBoundedApproximation_and_finrank_le a1 a3).1, hPos53⟩
    replace p := residues_mono p hLeInvS
    have p' := (hUnPos u p).2.2.1
    have t : u ∈ subspaceStabilizer L (range e.mulVecLin) := ⟨hReduce22 (hUnPos u p).1, fun y m => (hUnPos u p).2.2.2.1.le ⟨y, m, rfl⟩,
      fun y m => (hUnPos _ p').2.2.2.1.le ⟨y, m, rfl⟩⟩
    refine ⟨u, t, q 0 rfl, w u p _ _ (by positivity) la, fun a' m l z => ?_⟩
    have m' : corootSum v R ψ S - u⁻¹.1 *ᵥ a' ∈ range e.mulVecLin := sub_mem hMemRange (t.2.2 a' m)
    obtain ⟨u', p', f⟩ := hUnNeg _ ⟨m', h.boundedCoannihilator d m' fun x o => by
      rw [← killing_invariant t.1, mulVec_sub, mulVec_inv_mulVec2]; exact z _ ((q 0 rfl).le ⟨x, o, rfl⟩)⟩ (sub8 la' (w _ p' _ _ (by positivity) (pow_two B ▸ l)))
    refine ⟨u, u', p, residues_mono p' ?_, by rw [segmentProfile, ← neg_neg (u'.1 *ᵥ _), ← mulVec_neg, f, neg_add_eq_sub, sub_sub_cancel_left, neg_neg, mulVec_inv_mulVec2]⟩
    rw [← pow_mul, ← pow_add]
    exact hBPowMono ((by omega : _ ≤ C₁ + 2 * C₂ + 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  clear hUnPos hUnNeg fa w
  have lw := fun y m s => h.low (y := y) (s := s) (h.projection_zero_of_neg_eigenvector m)
  refine ⟨corootSum v R ψ S, S⁻¹, ⟨hSumMem14, fun z => ((h.mem_iff_cartan_sum_pos.2 β (h.mem_iff_cartan_sum_pos.1 β m)).1 m).ne' (Int.cast_eq_zero.1 ((alpha_corootSum β).symm.trans (by
    rw [z, map_zero]))), h.alpha_mulVec_fixed, hVecSpec, fun σ i _ => is_galois_of_algebraic_alg_closed σ i⟩, by positivity, ?_, ?_, fun 𝒜 is g o => ?_⟩
  · rw [← hs, inv_pow]
    exact (inv_mul_le_one_of_le₀ ((pow_le_pow_left₀ s0 hsLePow _).trans (pow_le_pow_right₀ S1.le hc)) (by positivity)).trans
      (one_le_pow₀ hBOne)
  · obtain ⟨u, t, q, l, f⟩ := key (P v R' e ψ S) inf_le_left (fun x a => (ad_preserves_range_and_parabolic scaleChain a).2) (fun y m s => h'.low (h'.projection_zero_of_neg_eigenvector m))
      (h'.isBoundedApproximation_and_finrank_le inf_le_left lw).2
    have hMulVecMemRange : u.1 *ᵥ corootSum v R ψ S ∈ range e.mulVecLin := t.2.1 _ hMemRange
    have := h'.htPos2 hMulVecMemRange fun x a y a' => by
      obtain ⟨x, p, rfl⟩ := q.ge a
      obtain ⟨y, p', rfl⟩ := q.ge a'
      rw [mulVecLin_apply, mulVecLin_apply, ← (CellAssignment.mem_G_iff.1 t.1).1.monoElt]
      exact (killing_invariant t.1 _ _).trans ((h.corootSum_killing_invariant m p).1 y p')
    exact ⟨_, (R'.dec _).1, f _ (sub_mem hMulVecMemRange this.1) (bounded_sub_sum_projections h'.hNormSmul.2.2.2 hBOne (by positivity) l) fun y a => by
      rw [sub_sub_cancel]; exact this.2 y a⟩
  have hRangeInvariant : ∀ g ∈ 𝒜, ∀ y ∈ range e.mulVecLin, g.1 *ᵥ y ∈ range e.mulVecLin := fun g m y p => (hSetCond scaleChain).2 (by
    rw [mulVec_mulVec, CellAssignment.mem_centralizer_singleton_iff2.1 (is.1 m).2, ← mulVec_mulVec, (hSetCond scaleChain).1 p])
  have hgMemG : g ∈ G L K := (is.1 o).1.1
  obtain ⟨u, t, q, -, f⟩ := key ((P v R e ψ S).map g.1.mulVecLin) (by rintro _ ⟨y, a, rfl⟩; exact hRangeInvariant g o y a.1) (by
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, a', rfl⟩
    exact ⟨_, (ad_preserves_range_and_parabolic scaleChain a).2 y a', (CellAssignment.mem_G_iff.1 hgMemG).1.monoElt x y⟩) (by
    rintro _ ⟨y, a, rfl⟩ s p q
    exact is.2 g o y _ (lw y a s p (inv_mulVec_mulVec2 g y ▸ (width_mulVec_bounds one_pos.le (is.1 (inv_mem o)).1 p q).1)))
    (Submodule.equivMapOfInjective g.1.mulVecLin (Function.LeftInverse.injective (g := (g⁻¹.1 *ᵥ ·)) (inv_mulVec_mulVec2 g)) _).finrank_eq.le
  refine f _ (hRangeInvariant g o _ hMemRange) (width_mulVec_bounds one_pos.le (is.1 o).1 (by positivity) (pow_two B ▸ la')).1 ?_
  rintro _ ⟨y, a, rfl⟩
  have c : ∀ u g : GL (Fin n) K, (P v R e ψ S).map g.1.mulVecLin ≤ (P v R e ψ S).map u.1.mulVecLin → ∀ y ∈ P v R e ψ S,
      (u⁻¹ * g).1 *ᵥ y ∈ P v R e ψ S := fun u g q y a => by
    obtain ⟨x, p, z⟩ := q ⟨y, a, rfl⟩
    rwa [segmentProfile, show g.1 *ᵥ y = u.1 *ᵥ x from z.symm, inv_mulVec_mulVec2]
  rw [mulVecLin_apply, sub_dotProduct, killing_invariant hgMemG, ← mulVec_inv_mulVec2 u (g.1 *ᵥ y), killing_invariant t.1, ← segmentProfile, sub_eq_zero]
  exact (h.corootSum_killing_invariant m a).2 (u⁻¹ * g) (mul_mem (inv_mem t) ⟨hgMemG, hRangeInvariant g o, hRangeInvariant _ (inv_mem o)⟩)
    ⟨(G L K).mul_mem ((G L K).inv_mem t.1) hgMemG, c u g q.ge, c g u q.le⟩
end PureShimura2.PadicLevelBounds.IntegralBoundedRelation
