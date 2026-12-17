/- Reading edition
Develops norm estimates for l-adic matrices and exponentials of adjoint maps, shows small
bracket-preserving automorphisms form a compact group, and conjugates centralizer slices
of nearby elements.
-/

import P.PureShimura.L.LAdicRepresentationStatementLibrary
import P.PureShimura.C.CongruenceTorsionApproximation

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound.A
open Matrix Filter Topology IsUltrametricDist PureShimura2.L PureShimura2.E.TorsionApproximation Module
open NormedSpace (exp)
open GeometricPointStabilizers (EntriesBounded2 centralizerSet lieNormalizer hHeightAux4 BoxInputIndex)
open scoped Nat
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice2 n}

theorem norm_inv_factorial_mul_pow_le_one {m : ℕ} (h : m ≠ 0) : ‖((m ! : ℚ_[l]))⁻¹‖ * ‖(l : ℚ_[l])‖ ^ m ≤ 1 := by
  have h1 : ¬ l ^ m ∣ m ! := fun d =>
    (padicValNat_factorial_lt_of_ne_zero l h).not_ge ((padicValNat_dvd_iff_le m.factorial_ne_zero).1 d)
  have h2 : ‖(l : ℚ_[l])‖ ^ m < ‖(m ! : ℚ_[l])‖ := lt_of_not_ge fun h =>
    h1 (by exact_mod_cast coordWeight (l := l) (z := (m ! : ℕ)) (j := m) (by rwa [Int.cast_natCast]))
  rw [norm_inv, inv_mul_le_iff₀ (lt_trans (pow_pos hrZeroCond m) h2), mul_one]
  exact h2.le

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[l] 𝔸] [IsUltrametricDist 𝔸]
theorem exists_exp_remainder_bound [CompleteSpace 𝔸] {δ : 𝔸} (h : ‖δ‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : ∃ r, exp δ = 1 + δ + r ∧ ‖r‖ * ‖(l : ℚ_[l])‖ ^ 2 ≤ ‖δ‖ ^ 2 ∧
    ∀ 𝒜 : NonUnitalSubalgebra ℚ_[l] 𝔸, IsClosed (𝒜 : Set 𝔸) → δ ∈ 𝒜 → r ∈ 𝒜 := by
  have p0 := hrZeroCond (l := l)
  have e : exp δ = ∑' m : ℕ, ((m ! : ℚ_[l]))⁻¹ • δ ^ m := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℚ_[l])) δ
  refine ⟨∑' m : ℕ, (((m + 2)! : ℚ_[l]))⁻¹ • δ ^ (m + 2), ?_, ?_, fun 𝒜 c m => tsum_mem c fun i => SMulMemClass.smul_mem _ ?_⟩
  · rw [e, ← (summable_norm_exp_terms h).of_norm.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  · rw [← le_div_iff₀ (by positivity)]
    refine norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun m => ?_
    rw [le_div_iff₀ (by positivity), norm_smul]
    have h1 : ‖δ ^ (m + 2)‖ ≤ ‖(l : ℚ_[l])‖ ^ m * ‖δ‖ ^ 2 := (norm_pow_le' δ (by omega)).trans (by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h.trans (pow_le_of_le_one p0.le trace_duality_and_real_span.le two_ne_zero)) m)
        (by positivity))
    have h2 := mul_le_mul_of_nonneg_right (norm_inv_factorial_mul_pow_le_one (l := l) (m := m + 2) (by omega)) (sq_nonneg ‖δ‖)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (by positivity)).trans
      (le_of_eq_of_le ?_ (h2.trans_eq (one_mul _)))
    ring
  · induction i with
    | zero => rw [zero_add, pow_two]; exact mul_mem m m
    | succ i ih => rw [add_right_comm, pow_succ]; exact mul_mem ih m

theorem power_limit_sub_one_quadratic_bound {δ X : 𝔸} (h : ‖δ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) {a : ℕ → 𝔸} (ha : ∀ k, 1 + (l : ℚ_[l]) ^ k • a k = δ ^ l ^ k)
    (hX : Tendsto a atTop (𝓝 X)) : ‖(l : ℚ_[l])‖ * ‖X - (δ - 1)‖ ≤ ‖δ - 1‖ ^ 2 := by
  have p0 := hrZeroCond (l := l)
  have p1 := trace_duality_and_real_span (l := l)
  have a0 : a 0 = δ - 1 := by
    have := ha 0
    rw [pow_zero, pow_zero, pow_one, one_smul] at this
    rw [← this, add_sub_cancel_left]
  rw [← a0] at h ⊢
  have h' : ‖a 0‖ ≤ ‖(l : ℚ_[l])‖ := h.trans (pow_le_of_le_one p0.le p1.le two_ne_zero)
  refine le_of_tendsto' ((hX.sub_const (a 0)).norm.const_mul _) fun k => ?_
  induction k with
  | zero => simp
  | succ k ih =>
    have b1 : ‖a k‖ ≤ ‖a 0‖ := by
      have := norm_add_le_max (a k - a 0) (a 0)
      rw [sub_add_cancel] at this
      exact this.trans (max_le (le_of_mul_le_mul_left (ih.trans (by nlinarith [norm_nonneg (a 0)])) p0) le_rfl)
    have n1 : ‖(l : ℚ_[l]) ^ k • a k‖ ≤ ‖a 0‖ := by
      rw [norm_smul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ p0.le p1.le)).trans b1
    obtain ⟨c, d, e⟩ := one_add_pow_eq (n1.trans (h'.trans p1.le)) l
    rw [ha, ← pow_mul, ← pow_succ, ← ha, add_assoc, add_right_inj, ← Nat.cast_smul_eq_nsmul ℚ_[l], mul_smul_comm, smul_comm,
      ← smul_add, pow_succ, mul_smul] at e
    have e' : (l : ℚ_[l]) • (a (k + 1) - a 0) = (l : ℚ_[l]) • (a k - a 0) + c * a k := by
      rw [smul_sub, smul_right_injective 𝔸 (pow_ne_zero k (relativeMass (l := l))) e, smul_sub]; abel
    rw [← norm_smul, e']
    refine (norm_add_le_max _ _).trans (max_le (by rwa [norm_smul]) ((norm_mul_le _ _).trans ?_))
    rw [pow_two]
    exact mul_le_mul (d.trans n1) b1 (norm_nonneg _) (norm_nonneg _)
end

theorem hNBoundReal {g : SquareMatrix n ℚ_[l]} {r : ℝ} (h : 0 ≤ r) : EntriesBounded2 r g ↔ ‖g‖ ≤ r := (matrix_norm_le_iff h).symm
theorem norm_mulVec_le2 (A : SquareMatrix n ℚ_[l]) (x : Vec2 n ℚ_[l]) : ‖A *ᵥ x‖ ≤ ‖A‖ * ‖x‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
  show ‖∑ j, A i j * x j‖ ≤ _ from norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => (norm_mul_le _ _).trans
    (mul_le_mul ((matrix_norm_le_iff (norm_nonneg A)).1 le_rfl i j) (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _))
theorem norm_mulVec_le_of_norm_le_one {A : SquareMatrix n ℚ_[l]} (h : ‖A‖ ≤ 1) (x : Vec2 n ℚ_[l]) : ‖A *ᵥ x‖ ≤ ‖x‖ :=
  (norm_mulVec_le2 A x).trans (mul_le_of_le_one_left (norm_nonneg _) h)
theorem norm_ad_le (x : Vec2 n ℚ_[l]) : ‖ad L ℚ_[l] x‖ ≤ ‖x‖ := norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ =>
  (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (nz (L.c i))).trans (norm_le_pi_norm x i))
theorem mul_le_scaled_pow_add_comm (x y : Vec2 n ℚ_[l]) : ‖ad L ℚ_[l] x *ᵥ y‖ ≤ ‖x‖ * ‖y‖ := (norm_mulVec_le2 _ _).trans (mul_le_mul_of_nonneg_right (norm_ad_le x) (norm_nonneg _))
theorem norm_sub_le_of_le_of_le {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le a (by rwa [norm_neg]))
theorem norm_add_le_of_le4 {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (norm_add_le_max _ _).trans (max_le a b)
theorem eq_zero_of_norm_le_mul_lt_one {E : Type} [NormedAddCommGroup E] {x : E} {c : ℝ} (h : ‖x‖ ≤ c * ‖x‖) (c1 : c < 1) : x = 0 :=
  norm_le_zero_iff.1 (by nlinarith [norm_nonneg x])
theorem mem_tensor_iff2 {a x : Vec2 n ℚ_[l]} : x ∈ tensor2 L a ↔ ad L ℚ_[l] a *ᵥ x = 0 := Iff.rfl
theorem mem_normalizer_iff4 {K : Type} [Field K] {V : centralizerSet n K} {a : Vec2 n K} : a ∈ lieNormalizer L V ↔ ∀ b ∈ V, ad L K a *ᵥ b ∈ V := by
  simp only [lieNormalizer, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [ad_mul_vec_antisymm, neg_mem_iff]

theorem finrank_map_add_finrank_inf_ker {K : Type} [Field K] (V : centralizerSet n K) (f : SquareMatrix n K) :
    finrank K (V.map f.mulVecLin) + finrank K ↥(V ⊓ LinearMap.ker f.mulVecLin) = finrank K V := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f.mulVecLin.domRestrict V), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
theorem finrank_map_eq_of_injective_on {K : Type} [Field K] {V : centralizerSet n K} {f : SquareMatrix n K} (h : ∀ x ∈ V, f *ᵥ x = 0 → x = 0) :
    finrank K (V.map f.mulVecLin) = finrank K V := by
  rw [← finrank_map_add_finrank_inf_ker V f, show V ⊓ LinearMap.ker f.mulVecLin = ⊥ from eq_bot_iff.2 fun x m => h x m.1 m.2, finrank_bot, add_zero]

theorem le_of_approx_contraction {S V : centralizerSet n ℚ_[l]} (le : S ≤ V) {c : ℝ} (c1 : c < 1) (h : ∀ x ∈ V, ∃ s ∈ S, ‖x - s‖ ≤ c * ‖x‖) : V ≤ S := fun x m => by
  obtain ⟨s, ms, e⟩ := S.closed_of_finiteDimensional.exists_infDist_eq_dist ⟨0, S.zero_mem⟩ x
  obtain ⟨s', ms', d⟩ := h _ (sub_mem m (le ms))
  have := Metric.infDist_le_dist_of_mem (x := x) (S.add_mem ms ms')
  rw [e, dist_eq_norm, dist_eq_norm, ← sub_sub] at this
  exact sub_eq_zero.1 (eq_zero_of_norm_le_mul_lt_one (this.trans d) c1) ▸ ms

variable {V : centralizerSet n ℚ_[l]} {v v' : SquareMatrix n ℚ_[l]}
theorem map_mem_adjoin {W W' : centralizerSet n ℚ_[l]} (le : W' ≤ W) (h : ∀ x ∈ V, ∀ w ∈ W, ad L ℚ_[l] x *ᵥ w ∈ W') {A : SquareMatrix n ℚ_[l]}
    (m : A ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)) : ∀ w ∈ W, A *ᵥ w ∈ W' := by
  induction m using NonUnitalAlgebra.adjoin_induction with
  | mem A m => obtain ⟨x, m, rfl⟩ := m; exact h x m
  | add A B _ _ a b => exact fun w m => (add_mulVec A B w).symm ▸ add_mem (a w m) (b w m)
  | zero => exact fun w _ => (zero_mulVec w).symm ▸ zero_mem _
  | mul A B _ _ a b => exact fun w m => mulVec_mulVec w A B ▸ a _ (le (b w m))
  | smul c A _ a => exact fun w m => (smul_mulVec c A w).symm ▸ W'.smul_mem c (a w m)
theorem norm_sub_one_le_sq (h : IsCongruenceAdjointElement L V v) : ‖v - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := (hNBoundReal (by positivity)).1 h.2.1
theorem exists_integral_inverse (h : IsCongruenceAdjointElement L V v) : ∃ v', v * v' = 1 ∧ ‖v‖ ≤ 1 ∧ ‖v'‖ ≤ 1 :=
  exists_inverse_norm_le_one ((norm_sub_one_le_sq h).trans_lt (pow_lt_one₀ hrZeroCond.le trace_duality_and_real_span two_ne_zero))
theorem norm_le_norm_mulVec (h : IsCongruenceAdjointElement L V v) (x : Vec2 n ℚ_[l]) : ‖x‖ ≤ ‖v *ᵥ x‖ := by
  obtain ⟨v', i, -, b⟩ := exists_integral_inverse h
  have := norm_mulVec_le_of_norm_le_one b (v *ᵥ x)
  rwa [mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec] at this
theorem one_mem7 : IsCongruenceAdjointElement L V 1 := ⟨fun x => by simp, fun i j => by simp, by simp⟩
theorem mul_mem10 (h : IsCongruenceAdjointElement L V v) (h' : IsCongruenceAdjointElement L V v') : IsCongruenceAdjointElement L V (v * v') := by
  obtain ⟨_, -, b, -⟩ := exists_integral_inverse h
  refine ⟨h.1.mul h'.1, (hNBoundReal (by positivity)).2 ?_, ?_⟩
  · rw [show v * v' - 1 = v * (v' - 1) + (v - 1) by noncomm_ring]
    exact norm_add_le_of_le4 ((norm_mul_le_of_norm_le_one b _).trans (norm_sub_one_le_sq h')) (norm_sub_one_le_sq h)
  · rw [show v * v' - 1 = (v - 1) * (v' - 1) + (v - 1) + (v' - 1) by noncomm_ring]
    exact add_mem (add_mem (mul_mem h.2.2 h'.2.2) h.2.2) h'.2.2
theorem map_stable_submodule_eq (h : IsCongruenceAdjointElement L V v) {W : centralizerSet n ℚ_[l]} (s : ∀ x ∈ V, ∀ w ∈ W, ad L ℚ_[l] x *ᵥ w ∈ W) : W.map v.mulVecLin = W :=
  Submodule.eq_of_le_of_finrank_eq (by
    rintro _ ⟨w, m, rfl⟩
    simpa [sub_mulVec] using add_mem (map_mem_adjoin le_rfl s h.2.2 w m) m)
    (finrank_map_eq_of_injective_on fun x _ e => norm_le_zero_iff.1 ((norm_le_norm_mulVec h x).trans_eq (by rw [e, norm_zero])))
theorem mulVec_eq_of_ad_annihilates (h : IsCongruenceAdjointElement L V v) {z : Vec2 n ℚ_[l]} (s : ∀ x ∈ V, ad L ℚ_[l] x *ᵥ z = 0) : v *ᵥ z = z := by
  have : (v - 1) *ᵥ z = 0 := map_mem_adjoin (W := ⨅ x ∈ V, tensor2 L x) (W' := ⊥) bot_le (fun x m w k => by
    simp only [Submodule.mem_iInf] at k; exact k x m) h.2.2 z (by simp only [Submodule.mem_iInf]; exact s)
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at this
theorem isClosed_adjoin_ad_image : IsClosed (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) : Set (SquareMatrix n ℚ_[l])) :=
  (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)).toSubmodule.closed_of_finiteDimensional
theorem exp_ad_mem_and_estimates {z : Vec2 n ℚ_[l]} (m : z ∈ V) (h : ‖z‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : IsCongruenceAdjointElement L V (exp (ad L ℚ_[l] z)) ∧ ‖exp (ad L ℚ_[l] z) - 1‖ ≤ ‖z‖ ∧
    ∃ r, exp (ad L ℚ_[l] z) = 1 + ad L ℚ_[l] z + r ∧ ‖r‖ * ‖(l : ℚ_[l])‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have h' := (norm_ad_le (L := L) z).trans h
  obtain ⟨r, e, b, c⟩ := exists_exp_remainder_bound h'
  have a : ad L ℚ_[l] z ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) := NonUnitalAlgebra.subset_adjoin _ ⟨z, m, rfl⟩
  replace e : exp (ad L ℚ_[l] z) = 1 + ad L ℚ_[l] z + r := e
  replace b := b.trans (pow_le_pow_left₀ (norm_nonneg _) (norm_ad_le z) 2)
  have k : ‖exp (ad L ℚ_[l] z) - 1‖ ≤ ‖z‖ := by
    rw [e, add_assoc, add_sub_cancel_left]
    exact norm_add_le_of_le4 (norm_ad_le z) (le_of_mul_le_mul_right (b.trans ((pow_two _).trans_le (mul_le_mul_of_nonneg_left h (norm_nonneg _))))
      (pow_pos hrZeroCond 2))
  refine ⟨⟨E.TorsionApproximation.exp_intertwines_ad_of_derivation h', (hNBoundReal (by positivity)).2 (k.trans h), ?_⟩, k, r, e, b⟩
  rw [e, add_assoc, add_sub_cancel_left]
  exact add_mem a (c _ isClosed_adjoin_ad_image a)
theorem anti_fixed_after_exp (x : Vec2 n ℚ_[l]) : Continuous fun v : SquareMatrix n ℚ_[l] => v *ᵥ x := Continuous.matrix_mulVec continuous_id continuous_const
theorem isClosed_setOf_bracket_preserving : IsClosed {v : SquareMatrix n ℚ_[l] | harm L v} := by
  have c0 : Continuous (ad L ℚ_[l]) := (adLinear L ℚ_[l]).continuous_on_pi
  simp only [harm, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_eq (continuous_id.mul continuous_const) ((c0.comp (anti_fixed_after_exp x)).mul continuous_id)
theorem isCompact_setOf_small : IsCompact {v | IsCongruenceAdjointElement L V v} := by
  have e : {v | IsCongruenceAdjointElement L V v} = Metric.closedBall 1 (‖(l : ℚ_[l])‖ ^ 2) ∩ ({v | harm L v} ∩ (· - 1) ⁻¹'
      (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) : Set (SquareMatrix n ℚ_[l]))) :=
    Set.ext fun v => ⟨fun h => ⟨mem_closedBall_iff_norm.2 (norm_sub_one_le_sq h), h.1, h.2.2⟩,
      fun h => ⟨h.2.1, (hNBoundReal (by positivity)).2 (mem_closedBall_iff_norm.1 h.1), h.2.2⟩⟩
  rw [e]
  exact (isCompact_closedBall (1 : SquareMatrix n ℚ_[l]) _).inter_right (isClosed_setOf_bracket_preserving.inter (isClosed_adjoin_ad_image.preimage (continuous_sub_right 1)))

theorem exists_conjugating_of_close_centralizers {b : ℝ} {a a' : Vec2 n ℚ_[l]} (haMem16 : a ∈ V) (ma' : a' ∈ V) (s : Lie.Sub L V) (b1 : 1 ≤ b) (add7 : ‖a‖ ≤ 1)
    (exists_fourth_roots : ∀ x ∈ V ⊓ tensor2 L a, V ⊓ tensor2 L a ≤ tensor2 L x) (dec : ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ x - ad L ℚ_[l] a *ᵥ z ∈ tensor2 L a)
    (scaleChain : b ^ 4 * ‖a' - a‖ ≤ ‖(l : ℚ_[l])‖ ^ 3) :
    ∃ v, (IsCongruenceAdjointElement L V v ∧ (V ⊓ tensor2 L a).map v.mulVecLin = V ⊓ tensor2 L a') ∧ ‖v - 1‖ ≤ b * ‖a' - a‖ := by
  have p0 := hrZeroCond (l := l)
  have p1 := trace_duality_and_real_span (l := l)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖a' - a‖ := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := hδ ▸ norm_nonneg _
  rw [← hδ] at scaleChain ⊢
  have hBBDelta : b * (b * δ) ≤ ‖(l : ℚ_[l])‖ ^ 3 := le_trans (by
    rw [← mul_assoc, ← pow_two]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b1 (by norm_num)) δ0) scaleChain
  have hBDeltaLe : b * δ ≤ ‖(l : ℚ_[l])‖ ^ 3 := (le_mul_of_one_le_left (by positivity) b1).trans hBBDelta
  have hPowLe45 : ‖(l : ℚ_[l])‖ ^ 3 ≤ ‖(l : ℚ_[l])‖ := pow_le_of_le_one p0.le p1.le (by norm_num)
  have hAdBound : ∀ k z x : Vec2 n ℚ_[l], ‖k‖ ≤ b * δ → ‖z‖ ≤ b * ‖x‖ → ‖ad L ℚ_[l] k *ᵥ z‖ ≤ ‖(l : ℚ_[l])‖ * ‖x‖ := fun k z x h h' =>
    (mul_le_scaled_pow_add_comm k z).trans ((mul_le_mul h h' (norm_nonneg _) (by positivity)).trans (by
      rw [mul_left_comm, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hBBDelta.trans hPowLe45) (norm_nonneg _)))
  obtain ⟨⟨v, k⟩, ⟨⟨hWitness, coordWeight⟩, hkMem, mk⟩, hClosedBall⟩ := (((isCompact_setOf_small (L := L) (V := V)).inter_right
    (Metric.isClosed_closedBall (x := 1) (ε := b * δ))).prod ((isCompact_closedBall (0 : Vec2 n ℚ_[l]) (b * δ)).inter_right
    (V ⊓ tensor2 L a).closed_of_finiteDimensional)).exists_isMinOn
    ⟨(1, 0), ⟨one_mem7, Metric.mem_closedBall_self (by positivity)⟩, Metric.mem_closedBall_self (by positivity), zero_mem _⟩
    (f := fun p => ‖a' - p.1 *ᵥ (a + p.2)‖)
    (continuous_const.sub (Continuous.matrix_mulVec continuous_fst (continuous_const.add continuous_snd))).norm.continuousOn
  rw [mem_closedBall_zero_iff] at hkMem
  rw [mem_closedBall_iff_norm] at coordWeight
  obtain ⟨_, -, hVSpec, -⟩ := exists_integral_inverse hWitness
  have hRange := map_stable_submodule_eq hWitness s
  obtain ⟨y, my, hMulVecEq⟩ := hRange.ge ma'
  replace hMulVecEq : v *ᵥ y = a' := hMulVecEq
  obtain ⟨x, hx⟩ : ∃ x, x = y - (a + k) := ⟨_, rfl⟩
  have hMax2 : x ∈ V := hx ▸ sub_mem my (add_mem haMem16 mk.1)
  have hxLe : ‖x‖ ≤ ‖a' - v *ᵥ (a + k)‖ := by rw [← hMulVecEq, ← mulVec_sub, ← hx]; exact norm_le_norm_mulVec hWitness x
  have hxLeDelta : ‖x‖ ≤ δ := hxLe.trans ((hClosedBall (a := (1, 0)) ⟨⟨one_mem7, Metric.mem_closedBall_self (by positivity)⟩,
    Metric.mem_closedBall_self (by positivity), zero_mem _⟩).trans_eq (by simp [hδ]))
  obtain ⟨z, correctedSubmonoid, nz, hzEq⟩ := dec x hMax2
  have hzNorm : ‖z‖ ≤ b * δ := nz.trans (mul_le_mul_of_nonneg_left hxLeDelta (by positivity))
  obtain ⟨k', hk'⟩ : ∃ k', k' = k + (x - ad L ℚ_[l] a *ᵥ z) := ⟨_, rfl⟩
  have hNormK : ‖k'‖ ≤ b * δ := hk' ▸ norm_add_le_of_le4 hkMem (norm_sub_le_of_le_of_le (hxLeDelta.trans (le_mul_of_one_le_left δ0 b1)) ((norm_mulVec_le_of_norm_le_one ((norm_ad_le a).trans add7) z).trans hzNorm))
  obtain ⟨hE, hESpec, r, hRSpec, hRBound⟩ := exp_ad_mem_and_estimates (L := L) (neg_mem correctedSubmonoid) (by
    rw [norm_neg]; exact hzNorm.trans (hBDeltaLe.trans (pow_le_pow_of_le_one p0.le p1.le (by norm_num))))
  have x0 : x = 0 := eq_zero_of_norm_le_mul_lt_one (hxLe.trans ((hClosedBall (a := (_, k')) ⟨⟨mul_mem10 hWitness hE, mem_closedBall_iff_norm.2 (by
      rw [show ∀ u, v * u - 1 = v * (u - 1) + (v - 1) from fun u => by noncomm_ring]
      exact norm_add_le_of_le4 ((norm_mul_le_of_norm_le_one hVSpec _).trans (hESpec.trans ((norm_neg z).trans_le hzNorm))) coordWeight)⟩, mem_closedBall_zero_iff.2 hNormK,
      hk' ▸ add_mem mk ⟨sub_mem hMax2 (s a haMem16 z correctedSubmonoid), hzEq⟩⟩).trans (by
    have e : y - (1 + ad L ℚ_[l] (-z) + r) *ᵥ (a + k') = -(ad L ℚ_[l] k' *ᵥ z) - r *ᵥ (a + k') := by
      rw [add_mulVec, add_mulVec, one_mulVec, ad_neg, neg_mulVec, ← ad_mul_vec_antisymm, ad_add, add_mulVec, eq_add_of_sub_eq hx.symm]
      nth_rw 1 [hk']
      abel
    show ‖a' - (v * exp (ad L ℚ_[l] (-z))) *ᵥ (a + k')‖ ≤ _
    rw [← hMulVecEq, ← mulVec_mulVec, ← mulVec_sub, hRSpec, e]
    refine (norm_mulVec_le_of_norm_le_one hVSpec _).trans (norm_sub_le_of_le_of_le (by rw [norm_neg]; exact hAdBound _ _ _ hNormK nz) ((norm_mulVec_le2 _ _).trans ((mul_le_of_le_one_right
      (norm_nonneg _) (norm_add_le_of_le4 add7 (hNormK.trans (hBDeltaLe.trans (hPowLe45.trans p1.le))))).trans (le_of_mul_le_mul_right (hRBound.trans ?_) (pow_pos p0 2)))))
    rw [norm_neg, pow_two]
    refine (mul_le_mul hzNorm nz (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_left_comm, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hBBDelta (norm_nonneg _)).trans_eq (by ring)))) p1
  rw [x0, eq_comm, sub_eq_zero] at hx
  have hyMem : y ∈ V ⊓ tensor2 L a := hx ▸ add_mem ⟨haMem16, ad_mulVec_self a⟩ mk
  have e1 : V ⊓ tensor2 L a = V ⊓ tensor2 L y := by
    refine Submodule.eq_of_le_of_finrank_le (le_inf inf_le_left (exists_fourth_roots y hyMem)) ?_
    have h1 := Submodule.finrank_mono (le_of_approx_contraction (S := V.map (ad L ℚ_[l] y).mulVecLin ⊔ V ⊓ tensor2 L a) (V := V)
      (sup_le (by rintro _ ⟨w, m, rfl⟩; exact s y my w m) inf_le_left) p1 fun w m => by
        obtain ⟨z, correctedSubmonoid, nz, kw⟩ := dec w m
        refine ⟨_, Submodule.add_mem_sup ⟨z, correctedSubmonoid, rfl⟩ ⟨sub_mem m (s a haMem16 z correctedSubmonoid), kw⟩, ?_⟩
        rw [mulVecLin_apply, Lie.monoElt, hx, ad_add, add_mulVec, show ∀ p q : Vec2 n ℚ_[l], w - (p + q + (w - p)) = -q from fun p q => by abel,
          norm_neg]
        exact hAdBound _ _ _ hkMem nz)
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (V.map (ad L ℚ_[l] y).mulVecLin) (V ⊓ tensor2 L a)
    exact Nat.le_of_add_le_add_left ((finrank_map_add_finrank_inf_ker V (ad L ℚ_[l] y)).le.trans (h1.trans h2))
  refine ⟨v, ⟨hWitness, le_antisymm ?_ fun w m => ?_⟩, coordWeight⟩
  · rw [e1]
    rintro _ ⟨w, m, rfl⟩
    exact ⟨hRange.le ⟨w, m.1, rfl⟩, mem_tensor_iff2.2 (by rw [← hMulVecEq, mulVecLin_apply, ← hWitness.1.monoElt, mem_tensor_iff2.1 m.2, mulVec_zero])⟩
  · obtain ⟨u, mu, rfl⟩ := hRange.ge m.1
    refine ⟨u, e1.ge ⟨mu, norm_le_zero_iff.1 ((norm_le_norm_mulVec hWitness _).trans_eq ?_)⟩, rfl⟩
    rw [mulVecLin_apply, hWitness.1.monoElt, hMulVecEq]
    exact norm_eq_zero.2 m.2

theorem centralizer_conjugation_statement : CentralizerConjugacyUnderPerturbation := fun _ _ _ _ _ _ _ _ haMem16 _ ma' s b1 add7 exists_fourth_roots dec scaleChain => (exists_conjugating_of_close_centralizers haMem16 ma' s b1 add7 exists_fourth_roots dec scaleChain).imp fun _ => And.left

theorem aeval_mem_subring6 {R : Type} [Ring R] (S : Subring R) {A : R} (h : A ∈ S) (g : Polynomial ℤ) : Polynomial.aeval A g ∈ S :=
  Algebra.adjoin_le (S := subalgebraOfSubring S) (Set.singleton_subset_iff.2 h) (Polynomial.aeval_mem_adjoin_singleton ℤ A)
variable (n l) in
def unitBallSubring : Subring (SquareMatrix n ℚ_[l]) where
  carrier := {A | ‖A‖ ≤ 1}
  mul_mem' a b := (norm_mul_le_of_norm_le_one a _).trans b
  one_mem' := quintic_arith_bound
  add_mem' := norm_add_le_of_le4
  zero_mem' := norm_zero.trans_le zero_le_one
  neg_mem' a := (norm_neg _).trans_le a
def diagonal_equalizer_stable {K : Type} [Field K] (V : centralizerSet n K) : Subalgebra K (SquareMatrix n K) where
  carrier := {A | ∀ x ∈ V, A *ᵥ x ∈ V}
  mul_mem' {A B} a b x m := mulVec_mulVec x A B ▸ a _ (b x m)
  add_mem' a b x m := (add_mulVec _ _ x).symm ▸ add_mem (a x m) (b x m)
  algebraMap_mem' c x m := by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem c m

variable {a : Vec2 n ℚ_[l]}
theorem exists_quasi_inverse_of_ad (h : truncWittVars L a) : ∃ Q : SquareMatrix n ℚ_[l], ‖Q‖ ≤ 1 ∧ ad L ℚ_[l] a * (1 - ad L ℚ_[l] a * Q) = 0 ∧
    ∀ S : Subalgebra ℚ_[l] (SquareMatrix n ℚ_[l]), ad L ℚ_[l] a ∈ S → Q ∈ S := by
  obtain ⟨add7, -, f, -, e, sp⟩ := h
  have e1 := f.X_mul_divX_add
  have e2 := f.divX.X_mul_divX_add
  by_cases c0 : f.coeff 0 = 0
  · rw [c0, map_zero, add_zero, ← e2] at e1
    generalize f.divX.coeff 0 = c at e1
    generalize f.divX.divX = g at e1
    have c1 : ‖(c : ℚ_[l])‖ = 1 := le_antisymm (Padic.norm_int_le_one c) (not_lt.1 fun d =>
      Polynomial.not_isUnit_X (sp.squarefree Polynomial.X ⟨g.map (Int.castRingHom (ZMod l)), by
        rw [← e1, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, eq_intCast,
          (ZMod.intCast_zmod_eq_zero_iff_dvd c l).2 (Padic.norm_intCast_lt_one_iff.1 d), map_zero, add_zero, mul_assoc]⟩))
    have c2 : (c : ℚ_[l]) ≠ 0 := norm_ne_zero_iff.1 (c1.trans_ne one_ne_zero)
    refine ⟨(-(c : ℚ_[l])⁻¹) • Polynomial.aeval (ad L ℚ_[l] a) g, ?_, smul_right_injective _ c2 ?_,
      fun S m => S.smul_mem (aeval_mem_subring6 S.toSubring m g) _⟩
    · rw [norm_smul, norm_neg, norm_inv, c1, inv_one, one_mul]
      exact aeval_mem_subring6 (unitBallSubring n l) ((norm_ad_le a).trans add7) g
    · rw [← e1, map_mul, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        ← Int.cast_smul_eq_zsmul ℚ_[l]] at e
      simp only
      rwa [← mul_smul_comm, smul_sub, ← mul_smul_comm, smul_smul, mul_neg, mul_inv_cancel₀ c2, neg_one_smul, mul_neg, sub_neg_eq_add,
        smul_zero, add_comm]
  · have := congrArg (· *ᵥ a) e
    rw [← e1, mul_comm] at this
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, add_mulVec,
      ← mulVec_mulVec, ad_mulVec_self, mulVec_zero, zero_add, smul_mulVec, one_mulVec, zero_mulVec] at this
    rw [(smul_eq_zero.1 this).resolve_left c0, ad_zero]
    exact ⟨0, norm_zero.trans_le zero_le_one, zero_mul _, fun S _ => zero_mem S⟩
theorem ad_annihilates_of_mem_adjoin {K : Type} [Field K] [CharZero K] {a b x : Vec2 n K} (h : ad L K b ∈ Algebra.adjoin K {ad L K a}) (m : ad L K a *ᵥ b = 0)
    (m' : ad L K a *ᵥ x = 0) : ad L K b *ᵥ x = 0 := by
  have k : ∀ B ∈ Algebra.adjoin K {ad L K a}, ∃ c : K, ∀ x, ad L K a *ᵥ x = 0 → B *ᵥ x = c • x := fun B m => by
    induction m using Algebra.adjoin_induction with
    | mem B m => exact ⟨0, fun x e => by rw [Set.mem_singleton_iff.1 m, e, zero_smul]⟩
    | algebraMap c => exact ⟨c, fun x _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add _ _ _ _ p q =>
      obtain ⟨c, p⟩ := p
      obtain ⟨d, q⟩ := q
      exact ⟨c + d, fun x e => by rw [add_mulVec, p x e, q x e, add_smul]⟩
    | mul _ _ _ _ p q =>
      obtain ⟨c, p⟩ := p
      obtain ⟨d, q⟩ := q
      exact ⟨d * c, fun x e => by rw [← mulVec_mulVec, q x e, mulVec_smul, p x e, smul_smul]⟩
  obtain ⟨c, e⟩ := k _ h
  rcases smul_eq_zero.1 ((e b m).symm.trans (ad_mulVec_self b)) with z | z
  · rw [e x m', z, zero_smul]
  · rw [z, ad_zero, zero_mulVec]
theorem projection_mulVec_of_mem {π : SquareMatrix n ℚ_[l]} (h : HasIntegralGrading L π V) {x : Vec2 n ℚ_[l]} (m : x ∈ V) : π *ᵥ x = x := by
  obtain ⟨y, rfl⟩ := h.2.2.2.1.ge m
  rw [mulVecLin_apply, mulVec_mulVec, h.2.1]
theorem mulVec_mem_of_integralGrading {π : SquareMatrix n ℚ_[l]} (h : HasIntegralGrading L π V) (x : Vec2 n ℚ_[l]) : π *ᵥ x ∈ V := h.2.2.2.1.le ⟨x, rfl⟩
theorem projection_killing_selfAdjoint {π : SquareMatrix n ℚ_[l]} (h : HasIntegralGrading L π V) (x y : Vec2 n ℚ_[l]) : (π *ᵥ x) ⬝ᵥ killingMatrix2 L ℚ_[l] *ᵥ y = x ⬝ᵥ killingMatrix2 L ℚ_[l] *ᵥ π *ᵥ y := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.2.2.1]
theorem ad_projection_eq_on_subspace {J : Vec2 n ℝ} (hIndexJ : J ∈ periodPoints2 L) {π : SquareMatrix n ℚ_[l]} (h : HasIntegralGrading L π V) (add7 : a ∈ lieNormalizer L V) {x : Vec2 n ℚ_[l]} (m : x ∈ V) :
    ad L ℚ_[l] (π *ᵥ a) *ᵥ x = ad L ℚ_[l] a *ᵥ x := by
  have w : ad L ℚ_[l] (π *ᵥ a) *ᵥ x - ad L ℚ_[l] a *ᵥ x ∈ V := sub_mem (h.2.2.2.2 _ (mulVec_mem_of_integralGrading h a) x m) (mem_normalizer_iff4.1 add7 x m)
  rw [← sub_eq_zero]
  rw [← sub_mulVec, ← ad_sub, ad_mul_vec_antisymm, neg_mem_iff] at w
  rw [← sub_mulVec, ← ad_sub, ad_mul_vec_antisymm, neg_eq_zero]
  refine eq_zero_of_mulVec_eq_zero (killing_det_ne_zero (R := ℚ_[l]) hIndexJ) (funext fun i => ?_)
  have e := projection_killing_selfAdjoint h (Pi.single i 1) (ad L ℚ_[l] x *ᵥ (π *ᵥ a - a))
  rw [projection_mulVec_of_mem h w, ← neg_neg (_ ⬝ᵥ _), ← killing_ad_mulVec_left, ← projection_mulVec_of_mem h (x := ad L ℚ_[l] x *ᵥ _) (h.2.2.2.2 x m _ (mulVec_mem_of_integralGrading h _)), projection_killing_selfAdjoint h, mulVec_sub π,
    projection_mulVec_of_mem h (mulVec_mem_of_integralGrading h a), sub_self] at e
  simpa using e.symm

theorem subspace_conjugation_statement : CentralizerConjugationToTorus := by
  rintro n L l _ ⟨J, hIndexJ⟩ a π V T' g g' c hRealTrans pj add7 hCondition gg le hT hTBound
  have p0 := hrZeroCond (l := l)
  have hPowLe45 : ‖(l : ℚ_[l])‖ ^ 3 < 1 := pow_lt_one₀ p0.le trace_duality_and_real_span (by norm_num)
  obtain ⟨Q, hQMem, hQSpec, mQ⟩ := exists_quasi_inverse_of_ad hRealTrans
  have sQ : ∀ x ∈ V, Q *ᵥ x ∈ V := mQ (diagonal_equalizer_stable V) (mem_normalizer_iff4.1 add7)
  have hAdCommQ : ad L ℚ_[l] a * Q = Q * ad L ℚ_[l] a := mQ (Subalgebra.centralizer _ {ad L ℚ_[l] a})
    (fun _ m => Set.mem_singleton_iff.1 m ▸ rfl) _ rfl
  have hMulVecExpand : ∀ x, (1 - ad L ℚ_[l] a * Q) *ᵥ x = x - ad L ℚ_[l] a *ᵥ Q *ᵥ x := fun x => by rw [sub_mulVec, one_mulVec, mulVec_mulVec]
  have hMemInter : ∀ x ∈ V, x - ad L ℚ_[l] a *ᵥ Q *ᵥ x ∈ V ⊓ tensor2 L a := fun x m =>
    ⟨sub_mem m (mem_normalizer_iff4.1 add7 _ (sQ x m)), mem_tensor_iff2.2 (by rw [← hMulVecExpand, mulVec_mulVec, hQSpec, zero_mulVec])⟩
  have hAdQBound : ∀ x ∈ T', ‖ad L ℚ_[l] a *ᵥ Q *ᵥ x‖ ≤ ‖(l : ℚ_[l])‖ ^ 3 * ‖x‖ := fun x m => by
    obtain ⟨x₀, m₀, d⟩ := hCondition x (le m)
    have e : ad L ℚ_[l] a *ᵥ Q *ᵥ x = Q *ᵥ ad L ℚ_[l] a *ᵥ (x - x₀) := by
      rw [mulVec_sub, mem_tensor_iff2.1 m₀.2, sub_zero, mulVec_mulVec, mulVec_mulVec, hAdCommQ]
    have d' := (norm_mulVec_le2 (g - g') x).trans (mul_le_mul_of_nonneg_right ((hNBoundReal (by positivity)).1 gg) (norm_nonneg _))
    rw [sub_mulVec, (hT x m).1] at d'
    rw [e]
    refine (norm_mulVec_le_of_norm_le_one hQMem _).trans ((norm_mulVec_le_of_norm_le_one ((norm_ad_le a).trans hRealTrans.1) _).trans (d.trans ((mul_le_mul_of_nonneg_left d' (by positivity)).trans_eq ?_)))
    rw [pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow, Padic.norm_p, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero),
      one_pow, one_mul]
  have hInterEq : V ⊓ tensor2 L (π *ᵥ a) = V ⊓ tensor2 L a := Submodule.ext fun x => and_congr_right fun m => by
    show _ *ᵥ x = 0 ↔ _ *ᵥ x = 0
    rw [ad_projection_eq_on_subspace hIndexJ pj add7 m]
  obtain ⟨a', ma', ea'⟩ := (Submodule.eq_of_le_of_finrank_le (S₁ := T'.map (1 - ad L ℚ_[l] a * Q).mulVecLin) (S₂ := V ⊓ tensor2 L a)
    (by rintro _ ⟨x, m, rfl⟩; rw [mulVecLin_apply, hMulVecExpand]; exact hMemInter x (le m)) (hTBound.trans_eq (finrank_map_eq_of_injective_on fun x m e => by
      rw [hMulVecExpand, sub_eq_zero] at e
      exact eq_zero_of_norm_le_mul_lt_one ((congrArg norm e).trans_le (hAdQBound x m)) hPowLe45).symm)).ge (hInterEq.le ⟨mulVec_mem_of_integralGrading pj a, ad_mulVec_self _⟩)
  rw [mulVecLin_apply, hMulVecExpand] at ea'
  have n1 : ‖π *ᵥ a‖ ≤ 1 := (norm_mulVec_le_of_norm_le_one ((hNBoundReal zero_le_one).1 pj.1) a).trans hRealTrans.1
  have hNormLeOne : ‖a'‖ ≤ 1 := by
    have := norm_add_le_max (π *ᵥ a) (ad L ℚ_[l] a *ᵥ Q *ᵥ a')
    rw [← eq_add_of_sub_eq ea'] at this
    exact (le_max_iff.1 this).elim (·.trans n1) fun h => by rw [eq_zero_of_norm_le_mul_lt_one (h.trans (hAdQBound a' ma')) hPowLe45, norm_zero]; exact zero_le_one
  obtain ⟨v, hWitness, ev⟩ := centralizer_conjugation_statement n L l ⟨J, hIndexJ⟩ V 1 _ (mulVec_mem_of_integralGrading pj a) a' (le ma') pj.2.2.2.2 le_rfl n1
    (by rw [hInterEq]; exact fun x m y m' => ad_annihilates_of_mem_adjoin (hRealTrans.2.1 x m.2) m.2 m'.2)
    (fun x m => ⟨_, sQ x m, (norm_mulVec_le_of_norm_le_one hQMem x).trans_eq (one_mul _).symm, by rw [ad_projection_eq_on_subspace hIndexJ pj add7 (sQ x m)]; exact (hInterEq.ge (hMemInter x m)).2⟩)
    (by rw [one_pow, one_mul, ← ea', sub_sub_cancel]; exact (hAdQBound a' ma').trans (mul_le_of_le_one_right (by positivity) hNormLeOne))
  rw [hInterEq] at ev
  exact ⟨v, hWitness, (Submodule.eq_of_le_of_finrank_le ((le_inf le (hT a' ma').2).trans ev.ge)
    ((Submodule.finrank_map_le _ _).trans hTBound)).symm⟩

theorem integralAuto_iff {g : SquareMatrix n ℚ_[l]} : hHeightAux4 L g ↔ harm L g ∧ ‖g‖ ≤ 1 ∧ ∃ g', g * g' = 1 ∧ ‖g'‖ ≤ 1 :=
  ⟨fun h => ⟨h.1.2, (hNBoundReal zero_le_one).1 h.2.1, _, mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 h.1.1), (hNBoundReal zero_le_one).1 h.2.2⟩,
    fun ⟨h, b, _, i, b'⟩ => ⟨⟨IsUnit.of_mul_eq_one _ i, h⟩, (hNBoundReal zero_le_one).2 b, (hNBoundReal zero_le_one).2 (inv_eq_right_inv i ▸ b')⟩⟩

theorem auxiliary_bound_of_function_estimate : LocalIntegrality2 := by
  rintro n L l _ ⟨J, hIndexJ⟩ G _ ϱ G₀ hG0Open hG0Spec x hMax2 ε e
  have p0 := hrZeroCond (l := l)
  have hAdMem : ad L ℚ_[l] x ∈ tangentSubmodule l (G₀.toSubmonoid.map ϱ) := (Submodule.span_le (p := (tangentSubmodule l _).comap (adLinear L ℚ_[l]))).2 (by
    rintro a ⟨g, m, -, t⟩
    obtain ⟨i, i0, -, hPowMem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hG0Spec g
    have t1 : Tendsto (fun j : ℕ => ϱ g ^ (m * l ^ j)) atTop (𝓝 1) := by
      simpa [smul_inv_smul₀ (pow_ne_zero _ (relativeMass (l := l)))] using ((tendsto_pow_prime_zero (l := l)).smul t).add_const 1
    have t2 := (tendsto_finset_sum (Finset.range i) fun k _ => t1.pow k).mul t
    have := (IsTangentAtOne.of_tendsto_scaled_mem (l := l) (G := G₀.toSubmonoid.map ϱ) (fun j => ⟨(g ^ i) ^ (m * l ^ j), G₀.pow_mem hPowMem _, by
      rw [← mul_smul_comm, smul_inv_smul₀ (pow_ne_zero _ relativeMass), geom_sum_mul, add_sub_cancel, map_pow, map_pow, pow_right_comm]⟩) t2).smul
      (i : ℚ_[l])⁻¹
    simp only [one_pow, Finset.sum_const, Finset.card_range, smul_mul_assoc, one_mul] at this
    rwa [← Nat.cast_smul_eq_nsmul ℚ_[l], inv_smul_smul₀ (Nat.cast_ne_zero.2 i0.ne')] at this) hMax2
  obtain ⟨C, C0, hC⟩ := (adLinear L ℚ_[l]).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 (ad_injective hIndexJ))
  have C1 : (0 : ℝ) < C := C0
  obtain ⟨η, hEtaPos, hη⟩ : ∃ η > 0, C * η < ε := ⟨ε / (2 * C), by positivity, by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith⟩
  obtain ⟨k, ⟨A, ⟨g₀, m₀, e₀⟩, dA⟩, hKSpec, hKAddTwo⟩ := ((hAdMem η hEtaPos).and ((eventually_norm_pow_mul_lt (l := l) (‖ad L ℚ_[l] x‖ + η) (pow_pos p0 2)).and
    (eventually_norm_pow_mul_lt (l := l) ((‖ad L ℚ_[l] x‖ + η) ^ 2) (mul_pos p0 hEtaPos)))).exists
  have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k relativeMass
  refine ⟨g₀, m₀, ‖(l : ℚ_[l])‖ ^ k * η, by positivity, fun g hgMem d => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, g - 1 = (l : ℚ_[l]) ^ k • B := ⟨_, (smul_inv_smul₀ t0 _).symm⟩
  have hBClose : ‖B - ad L ℚ_[l] x‖ ≤ η := by
    have := (hNBoundReal (by positivity)).1 d
    rw [e₀, ← sub_sub, hB, ← smul_sub, norm_smul, norm_pow] at this
    rw [← sub_add_sub_cancel B A]
    exact norm_add_le_of_le4 (le_of_mul_le_mul_left this (by positivity)) dA.le
  have hgClose : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ k * (‖ad L ℚ_[l] x‖ + η) := by
    rw [hB, norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_norm_le B (ad L ℚ_[l] x)]) (by positivity)
  obtain ⟨b, Y, a1, a2, -⟩ := size2 (l := l) (hgClose.trans hKSpec.le)
  obtain ⟨y, rfl⟩ := E.LevelThreeApproximation.shiftDerivation hIndexJ Y _ b (fun k => ⟨pow_ne_zero k relativeMass, by rw [a1]; exact isAut_pow hgMem.1.2 _⟩) tendsto_pow_prime_zero a2
  obtain ⟨y, rfl⟩ : ∃ y', y = (l : ℚ_[l]) ^ k • y' := ⟨_, (smul_inv_smul₀ t0 _).symm⟩
  have h3 := (power_limit_sub_one_quadratic_bound (hgClose.trans hKSpec.le) a1 a2).trans (pow_le_pow_left₀ (norm_nonneg _) hgClose 2)
  rw [hB, ad_smul, ← smul_sub, norm_smul, norm_pow, mul_left_comm, mul_pow, pow_two, mul_assoc] at h3
  refine ⟨y, _, ⟨1, one_pos, a2.congr fun j => by rw [one_mul, ← a1, add_sub_cancel_left, inv_smul_smul₀ (pow_ne_zero _ relativeMass)]⟩, t0,
    lt_of_le_of_lt ?_ hη⟩
  have := hC.le_mul_dist y x
  rw [dist_eq_norm, dist_eq_norm, ← sub_add_sub_cancel _ B] at this
  exact this.trans (mul_le_mul_of_nonneg_left (norm_add_le_of_le4 (le_of_mul_le_mul_left
    ((le_of_mul_le_mul_left h3 (by positivity)).trans hKAddTwo.le) p0) hBClose) C1.le)

end PureShimura2.EffectiveLieBound.A
