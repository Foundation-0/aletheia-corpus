/- Reading edition
Analyses root data adapted to an idempotent e, counting roots fixed by e and showing the
associated weighted squared Cartan sum is positive and at most n·n².
-/

import P.PureShimura.R.RootIdempotentEigenvalueFacts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.IntegralBoundedRelation
open Matrix Finset Instances3 ShiftedBaseIndex
open L (ad_mul_vec_antisymm ad_bracket_eq_commutator ad_smul ad_zero adLinear)
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {T : Submodule K (Vec2 n K)} (R : RootDecomposition L T) {e : SquareMatrix n K} {s y : Vec2 n K} {i : ℤ}
  {k β : Fin R.m}

theorem ad_mulVec_jacobi (a b c : Vec2 n K) : ad L K a *ᵥ ad L K b *ᵥ c = ad L K (ad L K a *ᵥ b) *ᵥ c + ad L K b *ᵥ ad L K a *ᵥ c := by
  rw [ad_bracket_eq_commutator, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]
include R in
theorem w0 (t : s ∈ T) (m : y ∈ T) : y ∈ wt L s 0 := mem_wt_iff.2 (by rw [(R.norm_charpoly_root_le s t).1 y m, Int.cast_zero, zero_smul])
theorem eventual_combined_estimate (t : s ∈ T) (h : R.α k s = i) : R.z k ∈ wt L s i := mem_wt_iff.2 (h ▸ ((R.norm_charpoly_root_le s t).2 k).1)
theorem isBounded_iff2 (t : s ∈ T) {c : ℕ} : residualTerm2 L c s ↔ ∀ k, ∃ i : ℤ, |i| ≤ c ∧ R.α k s = i :=
  ⟨fun z k => by
    by_contra! o
    exact (R.consequence_of_common_and_shared k).1 ((R.consequence_of_common_and_shared k).2.1.symm.trans (CellAssignment.weight_induction_of_bounded z (R.π k *ᵥ · = 0) (mulVec_zero _)
      (fun x y a b => by rw [mulVec_add, a, b, add_zero]) (fun j m y b => proj_mulVec_eq_zero_of_weight_ne R k t b (o j (abs_le.2 m))) _)),
  fun h => top_unique fun y _ => mem_hom_iff_intertwines R _ (le_biSup (wt L s) (i := 0) (by simp) (w0 R t (R.dec y).1)) fun k _ =>
    let ⟨_, a, b⟩ := h k; le_biSup (wt L s) (abs_le.1 a) (eventual_combined_estimate R t b)⟩
theorem center2 (h : Condition L e) (w : e *ᵥ y = y) (z : ad L K y * e = 0) : y = 0 := by
  obtain v | v := h.2.2.2.2 (_ ⊓ LinearMap.ker (LinearMap.mulRight K e ∘ₗ adLinear L K)) inf_le_left fun b y m => by
    rw [ad_mul_vec_antisymm, mulVec_mulVec, show ad L K y * e = 0 from m.2, zero_mulVec, neg_zero]; exact zero_mem _
  · exact v.le ⟨⟨y, w⟩, z⟩
  · obtain ⟨b, o⟩ := h.2.2.2.1
    exact (o (v.ge ⟨b, rfl⟩).2).elim
theorem monoElt (h : Condition L e) (w : e *ᵥ s = s) (w' : e *ᵥ y = y) : e *ᵥ ad L K s *ᵥ y = ad L K s *ᵥ y := by
  rw [mulVec_mulVec, ← h.2.2.1 s w, ← mulVec_mulVec, w']
theorem coroot_mem (k : Fin R.m) : R.c k ∈ T := (R.co k).1
theorem alpha_coroot (k j : Fin R.m) : R.α j (R.c k) = R.A k j := ((R.co k).2.2 j).1
structure PointCountHypotheses (e : SquareMatrix n K) : Prop where
  scaleChain : Condition L e
  sl : R.BoxRow e
  preservesToralSplit_of_structure : PreservesToralSplit R e
  conjIndex2 : ∀ k, e *ᵥ R.z k = R.z k → e *ᵥ R.z (R.conjIndex2 k) = R.z (R.conjIndex2 k) ∧ residualTerm2 L 2 (R.c k) ∧ ∀ j, j ≠ k → j ≠ R.conjIndex2 k → |R.A k j| ≤ 1
open Classical in
def H (e : SquareMatrix n K) : Finset (Fin R.m) := univ.filter fun k => e *ᵥ R.z k = R.z k
def M (e : SquareMatrix n K) (β : Fin R.m) : ℕ := ∑ j ∈ H R e, (R.A β j).natAbs ^ 2
variable {R}
theorem mem_fixedRoots_iff : k ∈ H R e ↔ e *ᵥ R.z k = R.z k := by simp [H]
theorem card_fixedRoots_le : (H R e).card ≤ n := (card_le_univ _).trans ((Fintype.card_fin _).trans_le (ShiftedBaseIndex.card R))
theorem rootWeight_pos_and_le (w : e *ᵥ R.z β = R.z β) : 0 < M R e β ∧ M R e β ≤ n * n ^ 2 :=
  ⟨sum_pos' (fun _ _ => zero_le) ⟨β, mem_fixedRoots_iff.2 w, by rw [(R.co β).2.1]; norm_num⟩, (sum_le_card_nsmul _ _ (n ^ 2) fun j _ =>
    Nat.pow_le_pow_left (by have := abs_le.1 ((R.co β).2.2 j).2; omega) 2).trans (Nat.mul_le_mul_right _ card_fixedRoots_le)⟩
variable [CharZero K] (h : PointCountHypotheses R e)
theorem EntrywiseAnalyticAt (k j : Fin R.m) : R.A (R.conjIndex2 k) j = -R.A k j ∧ R.A j (R.conjIndex2 k) = -R.A j k :=
  ⟨Int.cast_injective (α := K) (by rw [Int.cast_neg, ← alpha_coroot, ← alpha_coroot, RootDecomposition.c, root_opposite_opposite, ad_mul_vec_antisymm, map_neg, RootDecomposition.c]),
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← alpha_coroot, ← alpha_coroot, ((R.norm_charpoly_root_le _ (coroot_mem R j)).2 k).2])⟩
include h
theorem PointCountHypotheses.mem_roots_map_of_eval_eq_zero (w : e *ᵥ y = y) (o : R.π k *ᵥ y ≠ 0) : e *ᵥ R.z k = R.z k := (h.preservesToralSplit_of_structure.2 k).resolve_right fun z => o (by
  obtain ⟨c, q⟩ := exists_proj_eq_smul_rootVector R k y
  rw [← w, mulVec_mulVec, eq_mul_proj_of_eigen R k (A := R.π k * e) fun a m => by
    rw [mul_assoc, ← h.sl.1 a m, ← mul_assoc, proj_mul_ad_eq_smul_proj R k m, smul_mul_assoc], ← mulVec_mulVec, ← q, mulVec_smul, ← mulVec_mulVec, z,
    mulVec_zero, smul_zero])
theorem PointCountHypotheses.ex (t : s ∈ T) (w : e *ᵥ y = y) (m : y ∈ wt L s i) (hyPos : y ≠ 0) (i0 : i ≠ 0) : ∃ k, e *ᵥ R.z k = R.z k ∧
    ∀ s ∈ T, ∀ i j : ℤ, y ∈ wt L s i → R.α k s = j → i = j := by
  obtain ⟨k, o⟩ : ∃ k, R.π k *ᵥ y ≠ 0 := by
    by_contra! o
    exact smul_ne_zero (Int.cast_ne_zero.2 i0) hyPos ((mem_wt_iff.1 m).symm.trans
      ((R.norm_charpoly_root_le s t).1 y (mem_hom_iff_intertwines R T (R.dec y).1 fun k z => (z (o k)).elim)))
  exact ⟨k, h.mem_roots_map_of_eval_eq_zero w o, fun s t i j m q => by_contra fun z => o (proj_mulVec_eq_zero_of_weight_ne R k t m fun p => z (Int.cast_injective (p.symm.trans q)))⟩
omit [CharZero K] in
theorem PointCountHypotheses.alpha_mulVec_fixed (w : e *ᵥ R.z k = R.z k) (t : s ∈ T) : R.α k (e *ᵥ s) = R.α k s := by
  have := congrArg (· *ᵥ s) (h.scaleChain.2.2.1 _ w)
  simp only [← mulVec_mulVec] at this
  rw [ad_mul_vec_antisymm, ((R.norm_charpoly_root_le _ (h.preservesToralSplit_of_structure.1 s t)).2 k).1, ad_mul_vec_antisymm (R.z k), ((R.norm_charpoly_root_le s t).2 k).1, mulVec_neg, mulVec_smul, w, neg_inj] at this
  exact smul_left_injective K (R.consequence_of_common_and_shared k).1 this
omit [CharZero K] in
theorem PointCountHypotheses.coe_coeff_ne_zero (t : s ∈ T) (q : ∀ k, e *ᵥ R.z k = R.z k → R.α k s = 0) : ad L K s * e = 0 := ext_of_mulVec2 fun y => by
  rw [← mulVec_mulVec, zero_mulVec]
  exact idempotent_mulVec_mem R h.preservesToralSplit_of_structure (LinearMap.ker (ad L K s).mulVecLin) (R.norm_charpoly_root_le s t).1
    (fun k w => ((R.norm_charpoly_root_le s t).2 k).1.trans (by rw [q k w, zero_smul])) y
theorem PointCountHypotheses.up (w : e *ᵥ R.z β = R.z β) (o : ad L K (R.z β) *ᵥ R.z k ≠ 0) (d : k ≠ R.conjIndex2 β) : ∃ δ,
    (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) ∧ (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  have a : ∀ s ∈ T, ad L K s *ᵥ ad L K (R.z β) *ᵥ R.z k = (R.α k s + R.α β s) • ad L K (R.z β) *ᵥ R.z k := fun s t => by
    rw [ad_mulVec_jacobi, ((R.norm_charpoly_root_le s t).2 k).1, ((R.norm_charpoly_root_le s t).2 β).1, ad_smul, smul_mulVec, mulVec_smul, add_smul, add_comm]
  obtain ⟨δ, z⟩ : ∃ δ, R.π δ *ᵥ ad L K (R.z β) *ᵥ R.z k ≠ 0 := by
    by_contra! z
    exact d (R.inj _ _ fun s t => (eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 ((a s t).symm.trans ((R.norm_charpoly_root_le s t).1 _
      (mem_hom_iff_intertwines R T (R.dec _).1 fun k w => (w (z k)).elim)))).resolve_right o)).trans ((R.norm_charpoly_root_le s t).2 β).2.symm)
  exact ⟨δ, fun s t => smul_left_injective K z ((proj_mulVec_ad_mulVec_eq_smul R t δ _).symm.trans (by rw [a s t, mulVec_smul])),
    fun w' => h.mem_roots_map_of_eval_eq_zero (monoElt h.scaleChain w w') z⟩
theorem PointCountHypotheses.up' (w : e *ᵥ R.z β = R.z β) (a : R.A β k = -1) : ∃ δ,
    (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) ∧ (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  have d : k ≠ R.conjIndex2 β := fun q => by rw [q, (EntrywiseAnalyticAt β β).2, (R.co β).2.1] at a; omega
  refine h.up w (fun o => (R.consequence_of_common_and_shared k).1 ?_) d
  have c : ad L K (R.c β) *ᵥ R.z k = -R.z k := by rw [((R.norm_charpoly_root_le _ (coroot_mem R β)).2 k).1, alpha_coroot, a]; simp
  have b : ad L K (R.z β) *ᵥ ad L K (R.z (R.conjIndex2 β)) *ᵥ R.z k = -R.z k := by rw [ad_mulVec_jacobi, o, mulVec_zero, add_zero, ← c, RootDecomposition.c]
  have := congrArg (ad L K (R.z β) *ᵥ ·) (h.sl.2.1 _ k (h.conjIndex2 β w).1 d fun q => by rw [q, root_opposite_opposite, (R.co β).2.1] at a; omega)
  rw [ad_mulVec_jacobi, b, ← RootDecomposition.c, ad_mulVec_jacobi, c, ((R.norm_charpoly_root_le _ (coroot_mem R β)).2 _).1, ((R.norm_charpoly_root_le _ (coroot_mem R β)).2 _).2, eq_zero_of_zsmul_eq_zero, ad_smul, smul_mulVec, mulVec_neg,
    mulVec_zero] at this
  have : (4 : K) • ad L K (R.z (R.conjIndex2 β)) *ᵥ R.z k = 0 := by linear_combination (norm := module) -this
  rwa [(smul_eq_zero.1 this).resolve_left (by norm_num), mulVec_zero, zero_eq_neg] at b
theorem PointCountHypotheses.exists_reflected_root (w : e *ᵥ R.z β = R.z β) (k : Fin R.m) : ∃ δ, (∀ s ∈ T, R.α δ s = R.α k s - R.A β k * R.α β s) ∧
    (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  obtain rfl | d := eq_or_ne k β
  · exact ⟨R.conjIndex2 k, fun s t => by rw [((R.norm_charpoly_root_le s t).2 k).2, (R.co k).2.1]; push_cast; ring, fun _ => (h.conjIndex2 k w).1⟩
  obtain rfl | d' := eq_or_ne k (R.conjIndex2 β)
  · exact ⟨β, fun s t => by rw [((R.norm_charpoly_root_le s t).2 β).2, (EntrywiseAnalyticAt β β).2, (R.co β).2.1]; push_cast; ring, fun _ => w⟩
  obtain a | a | a : R.A β k = -1 ∨ R.A β k = 0 ∨ R.A β k = 1 := by have := abs_le.1 ((h.conjIndex2 β w).2.2 k d d'); omega
  · exact (h.up' w a).imp fun δ q => ⟨fun s t => by rw [q.1 s t, a]; push_cast; ring, q.2⟩
  · exact ⟨k, fun s t => by rw [a]; simp, id⟩
  · exact (h.up' (h.conjIndex2 β w).1 (by rw [(EntrywiseAnalyticAt β k).1, a])).imp fun δ q =>
      ⟨fun s t => by rw [q.1 s t, a, ((R.norm_charpoly_root_le s t).2 β).2]; push_cast; ring, q.2⟩
theorem PointCountHypotheses.change_support_weight_bound (w : e *ᵥ R.z β = R.z β) (t : s ∈ T) {v : Fin R.m → ℤ} (q : ∀ k, R.α k s = v k) :
    2 * ∑ j ∈ H R e, R.A β j * v j = v β * M R e β := by
  choose σ a b using h.exists_reflected_root w
  have c : ∀ j, R.A β (σ j) = -R.A β j := fun j => Int.cast_injective (α := K) (by
    rw [← alpha_coroot, a j _ (coroot_mem R β), alpha_coroot, eq_zero_of_zsmul_eq_zero]; push_cast; ring)
  have d : ∀ j, v (σ j) = v j - R.A β j * v β := fun j => Int.cast_injective (α := K) (by rw [← q, a j s t, q, q]; push_cast; rfl)
  have := sum_involution (s := H R e) (f := fun j => R.A β j * (2 * v j - R.A β j * v β)) (fun j _ => σ j)
    (fun j _ => by simp only [c, d]; ring) (fun j _ o z => o (by
      have := c j; rw [z] at this; simp only [show R.A β j = 0 by omega, zero_mul])) (fun j m => mem_fixedRoots_iff.2 (b j (mem_fixedRoots_iff.1 m)))
    fun j _ => R.inj _ _ fun s t => by rw [a _ s t, a j s t, c]; push_cast; ring
  rw [← sub_eq_zero, ← this, M, Nat.cast_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [Nat.cast_pow, Int.natAbs_sq]; ring
theorem PointCountHypotheses.frame_chart_exists (P : Fin R.m → Prop) (w : e *ᵥ R.z k = R.z k) (p : P k) (q : ∀ β γ, e *ᵥ R.z β = R.z β → e *ᵥ R.z γ = R.z γ →
    ¬ P β → P γ → ad L K (R.z β) *ᵥ R.z γ = 0) (w' : e *ᵥ R.z β = R.z β) : P β := by_contra fun o => by
  have m : ∀ y, y ∈ ⨅ β, ⨅ _ : e *ᵥ R.z β = R.z β ∧ ¬ P β, LinearMap.ker (ad L K (R.z β)).mulVecLin ↔
      ∀ β, e *ᵥ R.z β = R.z β ∧ ¬ P β → ad L K y *ᵥ R.z β = 0 := fun y => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, ad_mul_vec_antisymm y, neg_eq_zero]
  obtain v | v := h.scaleChain.2.2.2.2 (_ ⊓ _) inf_le_left fun b y ⟨⟨x, u⟩, z⟩ => ⟨⟨_, monoElt h.scaleChain (by rw [mulVec_mulVec, h.scaleChain.1])
      (by rw [← u, mulVecLin_apply, mulVec_mulVec, h.scaleChain.1])⟩, (m _).2 fun β p => by
    replace z := (m y).1 z
    have : ∀ x, (ad L K (R.z β) * ad L K y).mulVecLin x = ad L K y *ᵥ ad L K (R.z β) *ᵥ x := fun x => by
      rw [ad_mulVec_jacobi, z β p, ad_zero, zero_mulVec, zero_add, mulVec_mulVec, mulVecLin_apply]
    rw [ad_mul_vec_antisymm, ad_mul_vec_antisymm _ y, mulVec_neg, neg_neg, mulVec_mulVec]
    refine idempotent_mulVec_mem R h.preservesToralSplit_of_structure (LinearMap.ker (mulVecLin _)) (fun s t => (this s).trans ?_) (fun γ w => ?_) b
    · rw [ad_mul_vec_antisymm _ s, ((R.norm_charpoly_root_le s t).2 β).1, mulVec_neg, mulVec_smul, z β p, smul_zero, neg_zero]
    · by_cases c : P γ
      · exact (this _).trans (by rw [q β γ p.1 w p.2 c, mulVec_zero])
      · rw [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec, z γ ⟨w, c⟩, mulVec_zero]⟩
  · exact (R.consequence_of_common_and_shared k).1 (v.le ⟨⟨_, w⟩, (m _).2 fun β c => by rw [ad_mul_vec_antisymm, q β k c.1 w c.2 p, neg_zero]⟩)
  · have := (m _).1 (v.ge ⟨_, monoElt h.scaleChain w' (h.conjIndex2 β w').1⟩).2 β ⟨w', o⟩
    rw [((R.norm_charpoly_root_le _ (R.co β).1).2 β).1, smul_eq_zero] at this
    exact this.elim (fun z => two_ne_zero ((eq_zero_of_zsmul_eq_zero R β).symm.trans z)) (R.consequence_of_common_and_shared β).1
theorem PointCountHypotheses.frameZeroSet (w : e *ᵥ R.z k = R.z k) (t : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, |u k| ≤ 1 ∧ R.α k s = u k) :
    ∃ β, e *ᵥ R.z β = R.z β ∧ u β = 0 := by
  by_contra! o
  have a := fun β => h.frame_chart_exists (β := β) (fun j => j = k ∨ j = R.conjIndex2 k) w (.inl rfl) fun β γ b c p p' => by_contra fun z => by
    obtain ⟨δ, d, d'⟩ := h.up b z fun r => p (by
      rw [← root_opposite_opposite R β, ← r]; exact p'.elim (fun x => .inr (by rw [x])) fun x => .inl (by rw [x, root_opposite_opposite]))
    have : u δ = u γ + u β := Int.cast_injective (α := K) (by rw [Int.cast_add, ← (q δ).2, d s t, (q γ).2, (q β).2])
    have := abs_le.1 (q δ).1; have := abs_le.1 (q γ).1; have := abs_le.1 (q β).1
    have := o δ (d' c); have := o γ c; have := o β b
    omega
  have := LinearMap.finrank_le_finrank_of_injective (f := R.α k ∘ₗ (LinearMap.range e.mulVecLin ⊓ T).subtype)
    ((injective_iff_map_eq_zero _).2 fun ⟨x, ⟨b, m⟩, t⟩ z => Subtype.ext (center2 h.scaleChain
      (show e *ᵥ x = x by rw [← m, mulVecLin_apply, mulVec_mulVec, h.scaleChain.1]) (h.coe_coeff_ne_zero t fun j w => (a j w).elim (· ▸ z) fun r => by
        rw [r, ((R.norm_charpoly_root_le x t).2 k).2, neg_eq_zero]; exact z)))
  have := h.sl.2.2.trans this
  simp at this
theorem PointCountHypotheses.top {μ a : Vec2 n K} (t : μ ∈ T) (z : residualTerm2 L 1 μ) (o : e *ᵥ μ ≠ 0) (ta : a ∈ T) {v : Fin R.m → ℤ} (q : ∀ k, R.α k a = v k) :
    ∃ x ∈ T, ∃ u : Fin R.m → ℤ, x - e *ᵥ x = μ - e *ᵥ μ ∧ (∀ k, |u k| ≤ 1 ∧ R.α k x = u k) ∧
      (∃ k, e *ᵥ R.z k = R.z k ∧ u k ≠ 0) ∧ ∀ k, e *ᵥ R.z k = R.z k → 0 ≤ v k * u k := by
  obtain ⟨u, ⟨x, t, a1, a2, a3⟩, m⟩ := Set.exists_max_image {u : Fin R.m → ℤ | ∃ x ∈ T, x - e *ᵥ x = μ - e *ᵥ μ ∧
      (∀ k, |u k| ≤ 1 ∧ R.α k x = u k) ∧ ∃ k, e *ᵥ R.z k = R.z k ∧ u k ≠ 0} (fun u => ∑ j ∈ H R e, u j * v j)
    ((Set.finite_Icc (fun _ => -1) fun _ => 1).subset fun u ⟨_, _, _, a, _⟩ =>
      ⟨fun k => (abs_le.1 (a k).1).1, fun k => (abs_le.1 (a k).1).2⟩) (by
      choose u a using (isBounded_iff2 R t).1 z
      refine ⟨u, μ, t, rfl, a, ?_⟩
      by_contra! w
      exact o (center2 h.scaleChain (by rw [mulVec_mulVec, h.scaleChain.1]) (h.coe_coeff_ne_zero (h.preservesToralSplit_of_structure.1 μ t) fun k p => by
        rw [h.alpha_mulVec_fixed p t, (a k).2, w k p, Int.cast_zero])))
  refine ⟨x, t, u, a1, a2, a3, fun β w => by_contra fun l => ?_⟩
  have := m (fun j => u j - R.A β j * u β) ⟨x - (u β : K) • R.c β, sub_mem t (T.smul_mem _ (coroot_mem R β)), by
    rw [mulVec_sub, mulVec_smul, RootDecomposition.c, monoElt h.scaleChain w (h.conjIndex2 β w).1, sub_sub_sub_cancel_right, a1], fun k => ⟨by
      obtain ⟨δ, d, -⟩ := h.exists_reflected_root w k
      have : u δ = u k - R.A β k * u β := Int.cast_injective (α := K) (by
        rw [← (a2 δ).2, d x t, (a2 k).2, (a2 β).2]; push_cast; rfl)
      exact (congrArg abs this).ge.trans (a2 δ).1, by rw [map_sub, map_smul, (a2 k).2, alpha_coroot, smul_eq_mul]; push_cast; ring⟩, β, w, fun z => l (by
      simp only [(R.co β).2.1] at z; rw [show u β = 0 by omega, mul_zero])⟩
  simp only [sub_mul, sum_sub_distrib, mul_right_comm _ (u β), ← sum_mul] at this
  have k := congrArg (· * u β) (h.change_support_weight_bound w ta q)
  have p := mul_neg_of_neg_of_pos (not_le.1 l) (Int.natCast_pos.2 (rootWeight_pos_and_le w).1)
  nlinarith
theorem PointCountHypotheses.mul (t : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, |u k| ≤ 1 ∧ R.α k s = u k) : ∃ g ∈ T, e *ᵥ g = g ∧
    residualTerm2 L (n * (2 * (n * n ^ 2).factorial * n)) g ∧ ∀ k, e *ᵥ R.z k = R.z k → R.α k g = ((n * n ^ 2).factorial * u k : ℤ) := by
  choose! w hw using fun β (m : β ∈ H R e) => Nat.dvd_factorial (rootWeight_pos_and_le (mem_fixedRoots_iff.1 m)).1 (rootWeight_pos_and_le (mem_fixedRoots_iff.1 m)).2
  have g : ∑ β ∈ H R e, ((2 * w β * u β : ℤ) : K) • R.c β ∈ T := sum_mem fun β _ => T.smul_mem _ (coroot_mem R β)
  have a : ∀ k, R.α k (∑ β ∈ H R e, ((2 * w β * u β : ℤ) : K) • R.c β) = (∑ β ∈ H R e, 2 * w β * u β * R.A β k : ℤ) := fun k => by
    simp only [map_sum, map_smul, alpha_coroot, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  refine ⟨_, g, by
    rw [mulVec_sum]
    exact sum_congr rfl fun β m => by rw [mulVec_smul, RootDecomposition.c, monoElt h.scaleChain (mem_fixedRoots_iff.1 m) (h.conjIndex2 β (mem_fixedRoots_iff.1 m)).1], (isBounded_iff2 R g).2 fun k => ⟨_,
      (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * (n * n ^ 2).factorial * 1 * n : ℤ) fun β m => ?_).trans ?_), a k⟩,
    fun k p => (a k).trans (congrArg _ (mul_right_cancel₀ (Int.natCast_pos.2 (rootWeight_pos_and_le p).1).ne' ?_))⟩
  · rw [abs_mul, abs_mul, abs_mul, abs_two, Nat.abs_cast]
    gcongr
    exacts [Nat.le_of_dvd (Nat.factorial_pos _) (Dvd.intro_left _ (hw β m).symm), (q β).1, ((R.co β).2.2 k).2]
  · rw [nsmul_eq_mul, mul_one]; push_cast; gcongr; exact card_fixedRoots_le
  · rw [← h.change_support_weight_bound p g a, mul_assoc, ← h.change_support_weight_bound p t fun k => (q k).2]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun β m => ?_
    have := congrArg (2 * w β * u β * ·) (h.change_support_weight_bound (mem_fixedRoots_iff.1 m) (coroot_mem R k) (alpha_coroot R k))
    simp only [mul_sum] at this
    rw [hw β m, Nat.cast_mul]
    exact ((sum_congr rfl fun j _ => by ring).trans this).trans (by ring)
omit h

theorem hermitianDomain2 (structProps : structureProperties) : embeddingDomainCorrespondence := fun n => ⟨n * (2 * (n * n ^ 2).factorial * n), fun c hc L K _ _ T R e μ a d scaleChain sl t z o ta a0 hFactorEq hFactorAux => by
  have := (structProps n n L L K T R e e e d d ⟨scaleChain, scaleChain, scaleChain.1, rfl, fun a => (scaleChain.2.2.1 _ (by rw [mulVec_mulVec, scaleChain.1])).symm⟩ sl).2.2
  have h : PointCountHypotheses R e := ⟨scaleChain, sl, ⟨this.1, fun k => (this.2 k).1⟩, fun k => (this.2 k).2.2⟩
  have id : e * e = e ∧ eᵀ * killingMatrix2 L K = killingMatrix2 L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0) :=
    ⟨scaleChain.1, scaleChain.2.1, fun a w => ⟨scaleChain.2.2.1 a w, center2 scaleChain w⟩⟩
  choose v _ q using (isBounded_iff2 R ta).1 hFactorAux
  obtain ⟨x, hXSpec, u, ex, hUSpec, ⟨k, w, hCoordNeZero⟩, hTopAux⟩ := h.top t z o ta q
  have conjIndex2 : ∀ s ∈ T, ∀ (u : Fin R.m → ℤ), (∀ k, R.α k s = u k) → ∀ k, u (R.conjIndex2 k) = -u k := fun s t u q k =>
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← q, ← q, ((R.norm_charpoly_root_le s t).2 k).2])
  by_cases A : ∃ β, e *ᵥ R.z β = R.z β ∧ v β = 0 ∧ u β = 1
  · obtain ⟨β, b, exists_injective_family_of_distinct_fibers, b1⟩ := A
    have m := eventual_combined_estimate R ta (exists_injective_family_of_distinct_fibers ▸ q β)
    refine ⟨a, x, _, _, False, ⟨⟨id, ⟨hFactorEq, b, b, h.coe_coeff_ne_zero (sub_mem hXSpec (h.preservesToralSplit_of_structure.1 x hXSpec)) fun k p => by rw [map_sub, h.alpha_mulVec_fixed p hXSpec, sub_self], a0,
      (R.consequence_of_common_and_shared β).1⟩, ⟨hFactorAux, (isBounded_iff2 R hXSpec).2 fun k => ⟨_, (hUSpec k).1.trans (by norm_num), (hUSpec k).2⟩, w0 R ta hXSpec, m, m⟩,
      fun y i j p p1 p2 hyPos i0 => ?_, fun _ => eventual_combined_estimate R hXSpec (b1 ▸ (hUSpec β).2), False.elim⟩, ⟨ta, hXSpec, ⟨β, rfl⟩, ⟨β, rfl⟩, .inl ex⟩,
      ta, hFactorEq, a0, hFactorAux⟩, fun i y m _ => ⟨fun z => z ▸ m, fun l => mem_lowerFilt_of_weight_le l m⟩⟩
    obtain ⟨k, w, f⟩ := h.ex ta p p1 hyPos i0
    rw [f a ta i _ p1 (q k), f x hXSpec j _ p2 (hUSpec k).2]
    exact ⟨(hUSpec k).1, fun _ => hTopAux k w⟩
  have B : ∀ β, e *ᵥ R.z β = R.z β → v β = 0 → u β = 0 := fun β b exists_injective_family_of_distinct_fibers => by
    have : u β ≠ 1 := fun z => A ⟨β, b, exists_injective_family_of_distinct_fibers, z⟩
    have : -u β ≠ 1 := fun z => A ⟨_, (h.conjIndex2 β b).1, by rw [conjIndex2 a ta v q, exists_injective_family_of_distinct_fibers, neg_zero], (conjIndex2 x hXSpec u (fun k => (hUSpec k).2) β).trans z⟩
    have := abs_le.1 (hUSpec β).1
    omega
  obtain ⟨β, b, exists_injective_family_of_distinct_fibers⟩ := h.frameZeroSet w hXSpec hUSpec
  obtain ⟨g, tg, eg, hGSpec, hGCoordEq⟩ := h.mul hXSpec hUSpec
  have N : (0 : ℤ) < (n * n ^ 2).factorial := Int.natCast_pos.2 (Nat.factorial_pos _)
  have hGNeZero : g ≠ 0 := fun z => mul_ne_zero N.ne' hCoordNeZero (Int.cast_eq_zero.1 ((hGCoordEq k w).symm.trans (by rw [z, map_zero])))
  have b' := h.conjIndex2 β b
  have b1 : u (R.conjIndex2 β) = 0 := by rw [conjIndex2 x hXSpec u fun k => (hUSpec k).2, exists_injective_family_of_distinct_fibers, neg_zero]
  have hEFixesCoord : e *ᵥ R.c β = R.c β := monoElt scaleChain b b'.1
  have z0 : ∀ k, e *ᵥ R.z k = R.z k → u k = 0 → R.z k ∈ wt L g 0 := fun k w z => eventual_combined_estimate R tg (by rw [hGCoordEq k w, z, mul_zero])
  replace hGSpec := CellAssignment.boundedWeights_mono hGSpec hc
  refine ⟨g, R.c β, _, _, True, ⟨⟨id, ⟨eg, b, b'.1, by rw [hEFixesCoord, sub_self, ad_zero, zero_mul], hGNeZero, (R.consequence_of_common_and_shared β).1⟩,
    ⟨hGSpec, b'.2.1, w0 R tg (coroot_mem R β), z0 β b exists_injective_family_of_distinct_fibers, z0 _ b'.1 b1⟩, fun y i j p p1 p2 hyPos i0 => ⟨?_, fun o => (o trivial).elim⟩,
    fun o => (o trivial).elim, fun _ => ⟨hEFixesCoord, eventual_combined_estimate R (coroot_mem R β) ((R.co β).2.1 ▸ alpha_coroot R β β), eventual_combined_estimate R (coroot_mem R β) (by
      rw [alpha_coroot, (EntrywiseAnalyticAt β β).2, (R.co β).2.1]), rfl, (n * n ^ 2).factorial, fun y i p p1 hyPos => or_iff_not_imp_left.2 fun i0 => ?_⟩⟩,
    ⟨tg, coroot_mem R β, ⟨β, rfl⟩, ⟨_, rfl⟩, .inr hEFixesCoord⟩, tg, eg, hGNeZero, hGSpec⟩, fun i y m p => ?_⟩
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 hyPos i0
    rw [f g tg i _ p1 (hGCoordEq k w)] at i0
    rw [f _ (coroot_mem R β) j _ p2 (alpha_coroot R β k)]
    exact b'.2.2 k (fun r => i0 (by rw [r, exists_injective_family_of_distinct_fibers, mul_zero])) fun r => i0 (by rw [r, b1, mul_zero])
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 hyPos i0
    rw [f g tg i _ p1 (hGCoordEq k w)] at i0 ⊢
    rw [abs_mul, abs_of_pos N, (hUSpec k).1.antisymm (Int.one_le_abs (right_ne_zero_of_mul i0)), mul_one]
  · have f : ∀ k, R.π k *ᵥ y ≠ 0 → v k = i := fun k o => by_contra fun z =>
      o (proj_mulVec_eq_zero_of_weight_ne R k ta m fun r => z (Int.cast_injective ((q k).symm.trans r)))
    exact ⟨fun z => mem_hom_iff_intertwines R _ (w0 R tg (R.dec y).1) fun k o => z0 k (h.mem_roots_map_of_eval_eq_zero p o) (B k (h.mem_roots_map_of_eval_eq_zero p o) ((f k o).trans z)),
      fun l => mem_hom_iff_intertwines R _ (mem_lowerFilt_of_weight_le le_rfl (w0 R tg (R.dec y).1)) fun k o => mem_lowerFilt_of_weight_le (mul_nonpos_of_nonneg_of_nonpos N.le
        (((f k o).trans_le l).eq_or_lt.elim (fun z => (B k (h.mem_roots_map_of_eval_eq_zero p o) z).le)
          (nonpos_of_mul_nonneg_right (hTopAux k (h.mem_roots_map_of_eval_eq_zero p o))))) (eventual_combined_estimate R tg (hGCoordEq k (h.mem_roots_map_of_eval_eq_zero p o)))⟩⟩
end PureShimura2.PadicLevelBounds.IntegralBoundedRelation
