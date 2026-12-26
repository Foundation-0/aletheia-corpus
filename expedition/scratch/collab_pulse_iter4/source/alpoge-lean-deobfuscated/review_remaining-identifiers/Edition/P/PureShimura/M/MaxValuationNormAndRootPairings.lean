/- Reading edition
Develops the supremum valuation norm on vectors with submultiplicativity under the adjoint
action, then relates Killing pairings of coroots to traces and proves additivity and
symmetry of Cartan integers.
-/

import P.PureShimura.F.FiltrationStabilizerRelativeIndex

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.IntegralBoundedRelation
open Matrix Finset Instances3 ShiftedBaseIndex
open L (harm ad_mul_vec_antisymm ad_bracket_eq_commutator ad_neg ad_smul killing_symm killing_ad_mulVec_left)

theorem exists_cube_gap {ι : Type} [Fintype ι] (x : ι → ℝ) {s : ℝ} (h : 1 ≤ s) :
    ∃ k ≤ Fintype.card ι, ∀ i, s ^ 3 ^ k < x i → (s ^ 3 ^ k) ^ 3 ≤ x i := by
  by_contra! w
  choose f a b using fun k : Fin (Fintype.card ι + 1) => w k k.is_le
  have : ∀ k k', k < k' → f k ≠ f k' := fun k k' l e => ((b k).trans_le ((pow_mul s _ 3).ge.trans
    (pow_le_pow_right₀ h (Nat.pow_le_pow_right three_pos (show k + 1 ≤ k'.1 from l))))).not_gt (e ▸ a k')
  simpa using Fintype.card_le_of_injective f fun k k' e => le_antisymm (not_lt.1 fun l => this _ _ l e.symm)
    (not_lt.1 fun l => this _ _ l e)
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {v : Val K} {T W : Submodule K (Vec2 n K)} {R : RootDecomposition L T} {e p : SquareMatrix n K}
  {s x y : Vec2 n K} {k β δ : Fin R.m} {r t : ℝ} {g : GL (Fin n) K}
def digitIndex (v : Val K) (y : Vec2 n K) : ℝ := ⨆ i, v.ν (y i)
theorem digitIndex_nonneg : 0 ≤ digitIndex v y := Real.iSup_nonneg fun _ => v.ν.nonneg _
theorem bounded_by_max_valuation : logT v (digitIndex v y) y := le_ciSup (f := fun i => v.ν (y i)) (Finite.bddAbove_range _)
theorem digitIndex_le2 (h : logT v r y) (p : 0 ≤ r) : digitIndex v y ≤ r := Real.iSup_le h p
theorem digitIndex_smul (c : K) : digitIndex v (c • y) = v.ν c * digitIndex v y := by
  simp only [digitIndex, Pi.smul_apply, smul_eq_mul, map_mul, Real.mul_iSup_of_nonneg (v.ν.nonneg c)]
theorem digitIndex_pos (h : y ≠ 0) : 0 < digitIndex v y := let ⟨i, o⟩ := Function.ne_iff.1 h; (v.ν.pos o).trans_le (bounded_by_max_valuation i)
theorem max_valuation_ad_mulVec_le : digitIndex v (ad L K x *ᵥ y) ≤ digitIndex v x * digitIndex v y := digitIndex_le2 (RationalPeriodMap.mul_vec_eq_of_cm_fixed_torsion (fun i j => by
  rw [ad, Matrix.sum_apply]
  exact nu_sum_le _ digitIndex_nonneg fun k _ => (map_mul v.ν _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _)
    (ModularImageIndex.intMatrix_bounded_one (L.c k) i j)).trans (bounded_by_max_valuation k))) bounded_by_max_valuation digitIndex_nonneg digitIndex_nonneg) (mul_nonneg digitIndex_nonneg digitIndex_nonneg)
theorem digitIndex_mul_le (h : ∀ j k, v.ν (x j) * v.ν (y k) ≤ r) (p : 0 ≤ r) : digitIndex v x * digitIndex v y ≤ r := by
  rw [digitIndex, Real.iSup_mul_of_nonneg digitIndex_nonneg]
  exact Real.iSup_le (fun j => by rw [digitIndex, Real.mul_iSup_of_nonneg (v.ν.nonneg _)]; exact Real.iSup_le (h j) p) p
theorem nu_alpha_le_digitIndex (m : s ∈ T) (k : Fin R.m) : v.ν (R.α k s) ≤ digitIndex v s := le_of_mul_le_mul_right (by
  rw [← digitIndex_smul, ← ((R.norm_charpoly_root_le s m).2 k).1]; exact max_valuation_ad_mulVec_le) (digitIndex_pos (R.consequence_of_common_and_shared k).1)
theorem bounded_finset_sum11 {ι : Type} (S : Finset ι) {f : ι → Vec2 n K} (p : 0 ≤ r) (h : ∀ i ∈ S, logT v r (f i)) : logT v r (∑ i ∈ S, f i) :=
  fun j => by rw [Finset.sum_apply]; exact nu_sum_le _ p fun i m => h i m j
theorem bounded_sub_sum_projections (b : ∀ k, RationalPeriodMap v r (R.π k)) (p : 1 ≤ r) (q : 0 ≤ t) (h : logT v t y) : logT v (r * t) (y - ∑ k, R.π k *ᵥ y) :=
  sub8 (mono45 h (le_mul_of_one_le_left q p)) (bounded_finset_sum11 _ (by positivity) fun k _ => (b k).mul_vec_eq_of_cm_fixed_torsion h (by positivity) q)
theorem killing_invariant (m : g ∈ G L K) (x y : Vec2 n K) : (g.1 *ᵥ x) ⬝ᵥ killingMatrix2 L K *ᵥ g.1 *ᵥ y = x ⬝ᵥ killingMatrix2 L K *ᵥ y := by
  rw [← vecMul_transpose g.1 x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (CellAssignment.mem_G_iff.1 m).1.killingMatrix2 g.mul_inv]
def IsProjectionOnto (W : Submodule K (Vec2 n K)) (p : SquareMatrix n K) : Prop := (∀ y, p *ᵥ y ∈ W) ∧ ∀ y ∈ W, p *ᵥ y = y
theorem IsProjectionOnto.powAct (h : IsProjectionOnto W p) (m : g ∈ subspaceStabilizer L W) (a : ∀ y ∈ W, ad L K x *ᵥ y ∈ W) :
    (ad L K (g.1 *ᵥ x) * p).trace = (ad L K x * p).trace := by
  have b : p * (g⁻¹.1 * p * g.1) = g⁻¹.1 * p * g.1 := ext_of_mulVec2 fun y => by
    simp only [← mulVec_mulVec]; exact h.2 _ (m.2.2 _ (h.1 _))
  have c : g⁻¹.1 * p * g.1 * (ad L K x * p) = ad L K x * p := ext_of_mulVec2 fun y => by
    simp only [← mulVec_mulVec]; rw [h.2 (g.1 *ᵥ _) (m.2.1 _ (a _ (h.1 y))), inv_mulVec_mulVec2]
  rw [(CellAssignment.mem_G_iff.1 m.1).1.ad_mulVec_eq_conj g.mul_inv, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc, ← b, ← mul_assoc, trace_mul_comm, c]
theorem IsProjectionOnto.monoElt (h : IsProjectionOnto W p) (a : ∀ w ∈ W, ad L K x *ᵥ w ∈ W) (b : ∀ w ∈ W, ad L K y *ᵥ w ∈ W) :
    (ad L K (ad L K x *ᵥ y) * p).trace = 0 := by
  have c : ∀ x y, (∀ w ∈ W, ad L K y *ᵥ w ∈ W) → ad L K x * ad L K y * p = ad L K x * p * (ad L K y * p) := fun x y b =>
    ext_of_mulVec2 fun w => by simp only [← mulVec_mulVec]; rw [h.2 _ (b _ (h.1 w))]
  rw [ad_bracket_eq_commutator, sub_mul, trace_sub, c x y b, c y x a, trace_mul_comm, sub_self]
variable [CharZero K]
theorem selectByKeyOrder (k : Fin R.m) (a b : Vec2 n K) : (R.π (R.conjIndex2 k) *ᵥ a) ⬝ᵥ killingMatrix2 L K *ᵥ b = a ⬝ᵥ killingMatrix2 L K *ᵥ R.π k *ᵥ b := by
  rw [mulVec_mulVec, ← proj_opposite_transpose_killing, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
theorem root_value_le_of_proj_ne_zero (m : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, R.α k s = u k) {i : ℤ} (a : y ∈ lo L s i) (o : R.π k *ᵥ y ≠ 0) : u k ≤ i :=
  not_lt.1 fun l => o (lo_le_of_wt_le (LinearMap.ker (R.π k).mulVecLin) (fun _ b _ c => proj_mulVec_eq_zero_of_weight_ne R k m c fun z =>
    (b.trans_lt l).ne' (Int.cast_injective ((q k).symm.trans z))) a)
theorem traceOrthogonal (d : (killingMatrix2 L K).det ≠ 0) (m : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, R.α k s = u k)
    (a : ∀ x ∈ lo L s 0, x ⬝ᵥ killingMatrix2 L K *ᵥ y = 0) : y ∈ lo L s (-1) := by
  have z : ∀ w, (∀ x, x ⬝ᵥ killingMatrix2 L K *ᵥ w = 0) → w = 0 := fun w h => eq_zero_of_mulVec_eq_zero d (dotProduct_eq_zero_iff.1 fun x =>
    (dotProduct_comm _ _).trans (h x))
  refine mem_hom_iff_intertwines R _ ((congrArg (· ∈ lo L s (-1)) (z _ fun x => ?_)).mpr (zero_mem _)) fun k o => mem_lowerFilt_of_weight_le (not_lt.1 fun l => o (z _ fun x => ?_)) (eventual_combined_estimate R m (q k))
  · have := a _ (mem_lowerFilt_of_weight_le le_rfl (w0 R m (R.dec x).1))
    rwa [sub_dotProduct, sum_dotProduct, ← (Function.Involutive.bijective (root_opposite_opposite R)).sum_comp, sum_congr rfl fun k _ => selectByKeyOrder k x y,
      ← dotProduct_sum, ← mulVec_sum, ← dotProduct_sub, ← mulVec_sub] at this
  · obtain ⟨c, w⟩ := exists_proj_eq_smul_rootVector R (R.conjIndex2 k) x
    rw [← selectByKeyOrder, ← w]
    exact a _ (Submodule.smul_mem _ _ (mem_lowerFilt_of_weight_le (j := -u k) (by omega) (eventual_combined_estimate R m (by rw [((R.norm_charpoly_root_le s m).2 k).2, q, Int.cast_neg]))))
def killingPairing (R : RootDecomposition L T) (k : Fin R.m) : K := R.z (R.conjIndex2 k) ⬝ᵥ killingMatrix2 L K *ᵥ R.z k
omit [CharZero K] in
theorem coroot_killing_eq (k : Fin R.m) (y : Vec2 n K) : R.c k ⬝ᵥ killingMatrix2 L K *ᵥ y = R.z (R.conjIndex2 k) ⬝ᵥ killingMatrix2 L K *ᵥ ad L K y *ᵥ R.z k := by
  rw [RootDecomposition.c, killing_ad_mulVec_left, ad_mul_vec_antisymm, mulVec_neg, dotProduct_neg, neg_neg]
theorem coroot_pairing_eq_trace (k : Fin R.m) (y : Vec2 n K) : R.c k ⬝ᵥ killingMatrix2 L K *ᵥ y = killingPairing R k * (ad L K y * R.π k).trace := by
  have : killingPairing R k • R.π k = vecMulVec (R.z k) (R.z (R.conjIndex2 k) ᵥ* killingMatrix2 L K) := ext_of_mulVec2 fun w => by
    obtain ⟨c, q⟩ := exists_proj_eq_smul_rootVector R k w
    rw [vecMulVec_mulVec, ← dotProduct_mulVec, ← (R.consequence_of_common_and_shared (R.conjIndex2 k)).2.1, selectByKeyOrder, smul_mulVec, ← q, mulVec_smul, dotProduct_smul, smul_smul,
      op_smul_eq_smul, smul_eq_mul, mul_comm, killingPairing]
  rw [← smul_eq_mul, ← trace_smul, ← mul_smul_comm, this, mul_vecMulVec, trace_vecMulVec, dotProduct_comm (_ *ᵥ _),
    ← dotProduct_mulVec, coroot_killing_eq]
theorem not_forall_alpha_eq_zero (a : ∀ s ∈ T, R.α k s = 0) : False := two_ne_zero ((eq_zero_of_zsmul_eq_zero R k).symm.trans (a _ (coroot_mem R k)))
theorem cartan_int_add_of_root_add (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) (j : Fin R.m) : R.A j δ = R.A j k + R.A j β :=
  Int.cast_injective (α := K) (by rw [Int.cast_add, ← alpha_coroot, ← alpha_coroot, ← alpha_coroot, a _ (coroot_mem R j)])
variable (h : PointCountHypotheses R e)
include h
theorem PointCountHypotheses.hHost (w : e *ᵥ R.z β = R.z β) (k : Fin R.m) :
    (k = β ∧ R.A β k = 2) ∨ (k = R.conjIndex2 β ∧ R.A β k = -2) ∨ (-1 ≤ R.A β k ∧ R.A β k ≤ 1 ∧ β ≠ k ∧ β ≠ R.conjIndex2 k) := by
  obtain rfl | d := eq_or_ne k β
  · exact .inl ⟨rfl, (R.co k).2.1⟩
  obtain rfl | d' := eq_or_ne k (R.conjIndex2 β)
  · exact .inr (.inl ⟨rfl, by rw [(EntrywiseAnalyticAt β β).2, (R.co β).2.1]⟩)
  have := abs_le.1 ((h.conjIndex2 β w).2.2 k d d')
  exact .inr (.inr ⟨this.1, this.2, d.symm, fun q => d' (by rw [q, root_opposite_opposite])⟩)
theorem PointCountHypotheses.cartan_eq_neg_one (w : e *ᵥ R.z β = R.z β) (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) : R.A β k = -1 := by
  have := cartan_int_add_of_root_add a β
  rw [(R.co β).2.1] at this
  obtain ⟨rfl, -⟩ | ⟨-, b⟩ | ⟨-, b, -⟩ := h.hHost w δ
  · exact (not_forall_alpha_eq_zero fun s m => right_eq_add.1 (a s m)).elim
  all_goals obtain ⟨-, c⟩ | ⟨rfl, c⟩ | ⟨c, -⟩ := h.hHost w k
  any_goals omega
  exact (not_forall_alpha_eq_zero fun s m => by rw [a s m, ((R.norm_charpoly_root_le s m).2 β).2, neg_add_cancel]).elim
theorem PointCountHypotheses.ad_rootVector_eq_zero_of_cartan_nonneg (w : e *ᵥ R.z β = R.z β) (a : 0 ≤ R.A β k) : ad L K (R.z β) *ᵥ R.z k = 0 := by_contra fun o => by
  obtain ⟨δ, d, -⟩ := h.up w o fun q => by rw [q, (EntrywiseAnalyticAt β β).2, (R.co β).2.1] at a; omega
  have := h.cartan_eq_neg_one w d
  omega
theorem PointCountHypotheses.exists_ad_rootVector_eq_smul (w : e *ᵥ R.z β = R.z β) (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) : ∃ c : K,
    ad L K (R.z β) *ᵥ R.z k = c • R.z δ ∧ R.z k = c • ad L K (R.z (R.conjIndex2 β)) *ᵥ R.z δ := by
  have b : ad L K (R.z (R.conjIndex2 β)) *ᵥ ad L K (R.z β) *ᵥ R.z k = R.z k := by
    rw [ad_mulVec_jacobi, h.ad_rootVector_eq_zero_of_cartan_nonneg (k := k) (h.conjIndex2 β w).1 (by rw [(EntrywiseAnalyticAt β k).1, h.cartan_eq_neg_one w a]; norm_num), mulVec_zero, add_zero, ad_mul_vec_antisymm (R.z _), ad_neg, neg_mulVec,
      ((R.norm_charpoly_root_le _ (R.co β).1).2 k).1, ((R.co β).2.2 k).1, h.cartan_eq_neg_one w a]
    simp
  have c : ∀ s ∈ T, ad L K s *ᵥ ad L K (R.z β) *ᵥ R.z k = R.α δ s • ad L K (R.z β) *ᵥ R.z k := fun s t => by
    rw [ad_mulVec_jacobi, ((R.norm_charpoly_root_le s t).2 k).1, ((R.norm_charpoly_root_le s t).2 β).1, ad_smul, smul_mulVec, mulVec_smul, a s t, add_smul, add_comm]
  have o : ad L K (R.z β) *ᵥ R.z k ≠ 0 := fun o => (R.consequence_of_common_and_shared k).1 (by rw [← b, o, mulVec_zero])
  obtain t | ⟨j, l, t⟩ := mem_toral_or_eq_smul_root R fun s t => ⟨_, c s t⟩
  · exact (not_forall_alpha_eq_zero fun s m => (smul_eq_zero.1 ((c s m).symm.trans ((R.norm_charpoly_root_le s m).1 _ t))).resolve_right o).elim
  obtain rfl : j = δ := R.inj _ _ fun s m => smul_left_injective K o (show _ • _ = _ • _ by
    rw [← c s m, ← t, mulVec_smul, ((R.norm_charpoly_root_le s m).2 j).1, smul_comm])
  exact ⟨l, t.symm, by rw [← mulVec_smul, t, b]⟩
theorem PointCountHypotheses.sym (w : e *ᵥ R.z β = R.z β) (w' : e *ᵥ R.z k = R.z k) : R.A β k = R.A k β := by
  have := (h.change_support_weight_bound w (coroot_mem R k) (alpha_coroot R k)).symm.trans ((congrArg _ (sum_congr rfl fun _ _ => mul_comm _ _)).trans
    (h.change_support_weight_bound w' (coroot_mem R β) (alpha_coroot R β)))
  have m := (rootWeight_pos_and_le w).1
  have m' := (rootWeight_pos_and_le w').1
  obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨a, b, c, d⟩ := h.hHost w k
  · rfl
  · rw [(EntrywiseAnalyticAt β β).1, (EntrywiseAnalyticAt β β).2]
  obtain ⟨a', b'⟩ := abs_le.1 ((h.conjIndex2 k w').2.2 β c d)
  generalize R.A β k = x at *
  generalize R.A k β = y at *
  interval_cases x <;> interval_cases y <;> omega
theorem PointCountHypotheses.killingPairing (w : e *ᵥ R.z β = R.z β) (w' : e *ᵥ R.z k = R.z k) : killingPairing R β = killingPairing R k :=
  h.frame_chart_exists (IntegralBoundedRelation.killingPairing R · = IntegralBoundedRelation.killingPairing R k) w' rfl (fun β γ a b p q => h.ad_rootVector_eq_zero_of_cartan_nonneg a (Eq.ge (by_contra fun o => p (Eq.trans (by
    have := killing_symm (L := L) (R.c β) (R.c γ)
    rw [coroot_killing_eq, coroot_killing_eq, ((R.norm_charpoly_root_le _ (coroot_mem R γ)).2 β).1, ((R.norm_charpoly_root_le _ (coroot_mem R β)).2 γ).1, alpha_coroot, alpha_coroot, h.sym b a] at this
    simp only [mulVec_smul, dotProduct_smul] at this
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 o) this) q)))) w
theorem PointCountHypotheses.mem_iff_cartan_sum_pos {U : Finset (Fin R.m)} (u0 : ∀ k ∈ U, e *ᵥ R.z k = R.z k ∧ R.conjIndex2 k ∉ U) (u1 : ∀ β k δ, e *ᵥ R.z β = R.z β →
    e *ᵥ R.z k = R.z k → (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) → β ∉ U → k ∉ U → δ ∉ U) (w : e *ᵥ R.z k = R.z k) :
    k ∈ U ↔ 0 < ∑ β ∈ U, R.A β k := by
  have a : ∀ k, e *ᵥ R.z k = R.z k → R.conjIndex2 k ∉ U → 0 ≤ ∑ β ∈ U, R.A β k ∧ (k ∈ U → 0 < ∑ β ∈ U, R.A β k) := fun k w o => by
    choose σ a b using h.exists_reflected_root w
    have c : ∀ j, R.A k (σ j) = -R.A k j := fun j => Int.cast_injective (α := K) (by
      rw [← alpha_coroot, a j _ (coroot_mem R k), alpha_coroot, eq_zero_of_zsmul_eq_zero]; push_cast; ring)
    have d : ∀ j, σ (σ j) = j := fun j => R.inj _ _ fun s t => by rw [a _ s t, a j s t, c]; push_cast; ring
    have p : ∀ j ∈ U.filter (σ · ∉ U), 0 ≤ R.A k j := fun j m => not_lt.1 fun l => by
      obtain ⟨m, m'⟩ := mem_filter.1 m
      obtain ⟨-, q⟩ | ⟨rfl, -⟩ | ⟨q, -⟩ := h.hHost w j
      exacts [by omega, o m, u1 _ _ j (h.conjIndex2 k w).1 (b j (u0 j m).1) (fun s t => by
        rw [a j s t, ((R.norm_charpoly_root_le s t).2 k).2, show R.A k j = -1 by omega]; push_cast; ring) o m' m]
    rw [sum_congr rfl fun β m => h.sym (u0 β m).1 w, ← sum_filter_add_sum_filter_not U (σ · ∈ U), sum_involution (fun j _ => σ j)
      (fun j _ => by rw [c, add_neg_cancel]) (fun j _ o z => o (by have := c j; rw [z] at this; omega))
      (fun j m => by simpa only [mem_filter, d, and_comm] using m) fun j _ => d j, zero_add]
    refine ⟨sum_nonneg p, fun m => sum_pos' p ⟨k, mem_filter.2 ⟨m, ?_⟩, by rw [(R.co k).2.1]; norm_num⟩⟩
    rwa [R.inj (σ k) (R.conjIndex2 k) fun s t => by rw [a k s t, ((R.norm_charpoly_root_le s t).2 k).2, (R.co k).2.1]; push_cast; ring]
  refine ⟨fun m => (a k w (u0 k m).2).2 m, fun l => by_contra fun o => l.not_ge ?_⟩
  have := (a _ (h.conjIndex2 k w).1 (by rwa [root_opposite_opposite])).1
  rwa [sum_congr rfl fun β _ => (EntrywiseAnalyticAt k β).2, sum_neg_distrib, neg_nonneg] at this
end PureShimura2.PadicLevelBounds.IntegralBoundedRelation
