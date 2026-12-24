/- Reading edition
Studies exponentials of nilpotent adjoint elements, weight-space vanishing and nilpotency,
valuation bounds for scaled vectors, and builds bounded p-adic weight projectors and
congruence bounds for exponentials.
-/

import P.PureShimura.M.ModularImageFiniteIndexAssembly
import P.PureShimura.R.RingHomMapsOfWeightSpaces
import P.PureShimura.N.NilpotentExponentialUnipotents

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.NilpotentWeightDecomposition
open Matrix Finset PureShimura2.L CellAssignment ModularImageIndex
section
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K] {v : Val K} {x y y' z h : Vec2 n K} {g g' : GL (Fin n) K} {c : ℕ}
  {i k : ℤ} {r r' b : ℝ}
theorem eq_zero_of_large_weight (d : residualTerm2 L c x) (m : y ∈ wt L x k) (o : c < |k|) : y = 0 :=
  Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep (ad L K x).mulVecLin k) y m (d.ge.trans (iSup₂_le fun j a =>
    le_iSup₂_of_le (j : K) (fun e => o.not_ge ((Int.cast_injective (α := K) e : j = k) ▸ abs_le.2 a)) le_rfl) trivial)
theorem ad_nilpotent_of_nonzero_weight (d : residualTerm2 L c x) (m : y ∈ wt L x k) (o : k ≠ 0) : IsNilpotent (ad L K y) := ⟨2 * c + 1, exists_scaled_trace_projection d fun i a z p => by
  have : ∀ j : ℕ, ad L K y ^ j *ᵥ z ∈ wt L x (j * k + i) := fun j => by
    induction j with
    | zero => simpa using p
    | succ j q => rw [pow_succ', ← mulVec_mulVec, show ((j + 1 : ℕ) : ℤ) * k + i = k + (j * k + i) by push_cast; ring]; exact ad_mem_weightSpace_add m q
  rw [zero_mulVec]
  refine eq_zero_of_large_weight d (this _) ?_
  push_cast
  rcases o.lt_or_gt with o | o
  · exact lt_abs.2 (Or.inr (by nlinarith [a.2]))
  · exact lt_abs.2 (Or.inl (by nlinarith [a.1]))⟩
theorem exp_mulVec_sub_mem (e : ExponentVector L y g) (W : Submodule K (Vec2 n K)) (s : ∀ w ∈ W, ad L K y *ᵥ w ∈ W) (p : ad L K y *ᵥ ad L K y *ᵥ z ∈ W) :
    g.1 *ᵥ z - (z + ad L K y *ᵥ z) ∈ W := by
  obtain ⟨j, hj⟩ := e.1
  rw [e.2, IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_add_right j 2) hj), sum_range_succ', sum_range_succ']
  simp only [add_mulVec, sum_mulVec, smul_mulVec, zero_add, pow_one, pow_zero, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, one_mulVec, add_assoc, add_comm z, add_sub_cancel_right]
  refine sum_mem fun i m => W.smul_of_tower_mem _ ?_
  clear m
  rw [pow_add, ← mulVec_mulVec]
  induction i with
  | zero => rwa [pow_zero, one_mulVec, pow_succ, pow_one, ← mulVec_mulVec]
  | succ i q => rw [pow_succ' _ i, ← mulVec_mulVec]; exact s _ q
theorem exp_mulVec_of_ad_sq_zero (e : ExponentVector L y g) (p : ad L K y *ᵥ ad L K y *ᵥ z = 0) : g.1 *ᵥ z = z + ad L K y *ᵥ z :=
  sub_eq_zero.1 (exp_mulVec_sub_mem e ⊥ (fun w m => by rw [m]; exact mulVec_zero _) p)
theorem exp_fixes_of_ad_zero (e : ExponentVector L y g) (p : ad L K y *ᵥ z = 0) : g ∈ vecStabilizer z := mem_stabilizer_iff3.2 (by rw [exp_mulVec_of_ad_sq_zero e (by rw [p, mulVec_zero]), p, add_zero])
theorem exponent_unique (e : ExponentVector L y g) (e' : ExponentVector L y g') : g = g' := Units.ext (e.2.trans e'.2.symm)
theorem exponentVector_add (e : ExponentVector L y g) (e' : ExponentVector L y' g') (p : ad L K y *ᵥ y' = 0) : ExponentVector L (y + y') (g * g') := by
  have : Commute (ad L K y) (ad L K y') := sub_eq_zero.1 (by rw [← ad_bracket_eq_commutator, p, ad_zero])
  rw [ExponentVector, ad_add, Units.val_mul, e.2, e'.2]
  exact ⟨this.isNilpotent_add e.1 e'.1, (IsNilpotent.exp_add_of_commute this e.1 e'.1).symm⟩
theorem exponentVector_zero : ExponentVector L (0 : Vec2 n K) 1 := by rw [ExponentVector, ad_zero]; exact ⟨.zero, IsNilpotent.exp_zero.symm⟩
theorem mem_lieGroup_of_exponent (e : ExponentVector L y g) : g ∈ G L K := exp_ad_mem_G e.1 e.2
theorem exists_exp_oneParameter (p : IsNilpotent (ad L K y)) : ∃ X : K → GL (Fin n) K, ∀ s, ExponentVector L (s • y) (X s) ∧ ∀ s', (X s')⁻¹ * X s = X (s - s') := by
  have k : ∀ s : K, ∃ g, ExponentVector L (s • y) g := fun s => have : IsNilpotent (ad L K (s • y)) := ad_smul (L := L) s y ▸ p.smul s
    ⟨expAdUnit this, this, rfl⟩
  choose X hX using k
  refine ⟨X, fun s => ⟨hX s, fun s' => inv_mul_eq_of_eq_mul (exponent_unique (hX s) ?_)⟩⟩
  have := exponentVector_add (hX s') (hX (s - s')) (by rw [ad_smul, smul_mulVec, mulVec_smul, ad_mulVec_self, smul_zero, smul_zero])
  rwa [← add_smul, add_sub_cancel] at this
omit [CharZero K]
theorem commute_ad_of_fixes (a : g ∈ G L K) (f : g ∈ vecStabilizer h) : g.1 * ad L K h = ad L K h * g.1 := by rw [(mem_G_iff.1 a).1, mem_stabilizer_iff3.1 f]
theorem mem_filtered_of_congruence_fixed (p : 0 ≤ r) (a : g ∈ congruenceSubgroup3 L v r) (f : g ∈ vecStabilizer h) : g ∈ filtrationApproxSubgroup L v h r' := by
  have k : ∀ g ∈ congruenceSubgroup3 L v r, g ∈ vecStabilizer h → RationalPeriodMap v 1 g.1 ∧ ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → logT v s x → ∃ y ∈ lo L h i, logT v s y ∧
      logT v (|r'| * s) (g.1 *ᵥ x - y) := fun g a f => have := ((mem_width_iff p).1 a).2.1.1
    ⟨this, fun i x m s q u => ⟨_, mulVec_mem_lowerFilt_of_intertwine (commute_ad_of_fixes a.1 f) m, one_mul s ▸ this.mul_vec_eq_of_cm_fixed_torsion u one_pos.le q, fun j => by simp; positivity⟩⟩
  exact ⟨k g a f, k _ (inv_mem a) (inv_mem f)⟩
theorem mem_filtered_of_congruence (p : 0 ≤ r) (a : g ∈ congruenceSubgroup3 L v r) : g ∈ filtrationApproxSubgroup L v h r := by
  have k : ∀ g ∈ congruenceSubgroup3 L v r, RationalPeriodMap v 1 g.1 ∧ ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → logT v s x → ∃ y ∈ lo L h i, logT v s y ∧
      logT v (|r| * s) (g.1 *ᵥ x - y) := fun g a => ⟨a.2.1.1, fun i x m s q u => ⟨x, m, u, by
    simpa only [sub_mulVec, one_mulVec] using RationalPeriodMap.mul_vec_eq_of_cm_fixed_torsion (A := g.1 - 1) a.2.1.2 u (abs_nonneg r) q⟩⟩
  exact ⟨k g a, k _ (inv_mem a)⟩
theorem bounded_smul2 {ι : Type} {x : ι → K} {s : K} (a : v.ν s ≤ r) (p : logT v r' x) : logT v (r * r') (s • x) := fun j =>
  (map_mul _ _ _).trans_le (mul_le_mul a (p j) (v.ν.nonneg _) ((v.ν.nonneg _).trans a))
theorem bounded_mono242 {ι : Type} {x : ι → K} (p : logT v r x) (l : r ≤ r') : logT v r' x := fun j => (p j).trans l
theorem bounded_neg9 {ι : Type} {x : ι → K} (p : logT v r x) : logT v r (-x) := fun j => (v.ν.map_neg _).trans_le (p j)
theorem exists_normalized_scaling2 (v : Val K) (d : y ≠ 0) : ∃ (s : K) (j : Fin n), (s • y) j = 1 ∧ logT v 1 (s • y) := by
  obtain ⟨j₀, h₀⟩ := Function.ne_iff.1 d
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun j => v.ν (y j)) ⟨j₀, mem_univ _⟩
  have p := (v.ν.pos h₀).trans_le (hj j₀ (mem_univ _))
  exact ⟨(y j)⁻¹, j, inv_mul_cancel₀ (v.ν.pos_iff.1 p), fun i => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ p, mul_one]; exact hj i (mem_univ _)⟩
theorem killing_det_ne_zero_of_bounds (o : withinBounds L v c b) : (killingMatrix2 L K).det ≠ 0 := fun e => by simpa [e, not_le.2 one_pos] using o.2
end
theorem eq_of_padic_close {l : ℕ} [Fact l.Prime] {a u p j j' : ℕ} (h : j < l ^ (a - u)) (h' : j' < l ^ (a - u)) (pu : p ≤ u)
    (d : ‖(j : ℚ_[l]) - j'‖ * l ^ a ≤ l ^ p) : j = j' := by
  have l1 : (1 : ℝ) < l := Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt
  rcases le_total a u with o | o
  · rw [Nat.sub_eq_zero_of_le o, pow_zero] at h h'; omega
  have := (Padic.norm_int_le_pow_iff_dvd (p := l) (j - j') (a - u)).1 (by
    rw [Nat.cast_sub o, neg_sub, zpow_sub₀ (one_pos.trans l1).ne', zpow_natCast, zpow_natCast, le_div_iff₀ (by positivity)]
    push_cast
    exact d.trans (pow_le_pow_right₀ l1.le pu))
  have := Int.eq_zero_of_abs_lt_dvd this (by rw [← Nat.cast_pow, abs_lt]; omega)
  omega
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t g : padicGL n l} (d : SameWeightHeightLe L l c a β B δ w t)
  {y : Vec2 n ℚ_[l]}
theorem integerLogHeight (k : ℕ) : (1 : ℝ) ≤ l ^ k := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)
theorem pow_le_pow_of_le4 {j k : ℕ} (h : j ≤ k) : (l : ℝ) ^ j ≤ l ^ k := pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) h
theorem prime_pow_inv_anti {j k : ℕ} (h : j ≤ k) : ((l : ℝ) ^ k)⁻¹ ≤ ((l : ℝ) ^ j)⁻¹ := inv_anti₀ (one_pos.trans_le (integerLogHeight j)) (pow_le_pow_of_le4 h)
theorem padicVal_zpow (k : ℤ) : (padicVal l).ν ((l : ℚ_[l]) ^ k) = (l : ℝ) ^ (-k) := Padic.norm_p_zpow k
include d in
theorem inv_pow_le_norm_of_dvd_factorial {k : ℕ} (h : k ≤ 3) (j : ℕ) (m : j ∣ k.factorial) : ((l : ℝ) ^ β)⁻¹ ≤ ‖(j : ℚ_[l])‖ := by
  obtain ⟨i, e⟩ := m
  have := (withinBounds_factorial _ L d.ok.1).2 k (by have := d.ok.1.1; omega)
  rw [e, Nat.cast_mul, map_mul] at this
  exact (inv_le_iff_one_le_mul₀' (one_pos.trans_le (integerLogHeight β))).2 (this.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right ((padicVal l).ν.nonneg _) (val_natCast_le_one3 _ i)) (by positivity)))
include d in
theorem hLower8 {k : ℕ} (h : β ≤ k) : congruenceSubgroup3 L (padicVal l) (l ^ k)⁻¹ ≤ ProductExpansionNormBounds L l := width_mono2 (by positivity) ((prime_pow_inv_anti h).trans (inv_pow_le_norm_of_dvd_factorial d le_rfl 3 ⟨2, rfl⟩))
theorem exponent_mem_centralizers (e : ExponentVector L y g) (m : d.e *ᵥ y = y) : g ∈ genericFiberMap {d.e, w.1} ∧ g ∈ vecStabilizer (d.x - d.e *ᵥ d.x) ∧ g ∈ vecStabilizer d.h' ∧
    (y ∈ wt L d.h 0 → g ∈ vecStabilizer d.h ∧ g ∈ genericFiberMap {δ.1, w.1}) := by
  have k : ad L _ y * (1 - d.e₁) = 0 := by
    rw [mul_sub, ← d.cut.1, ← ad_mulVec_center_eq_mul d.cut.1, ← m, mulVec_mulVec, d.cut.2.2.1, mul_one, sub_self]
  have hWCommutesG : w.1 * g.1 = g.1 * w.1 := e.2 ▸ commute_exp_of_commute e.1 (commute_ad_of_fixes d.ww.1 (mem_stabilizer_iff3.2 (by rw [← m, mulVec_mulVec, d.ww.2.1])))
  refine ⟨mem_centralizer_iff7.2 (by rintro _ (rfl | rfl); exacts [e.2 ▸ commute_exp_of_commute e.1 (d.ty.1.main_of_bounds.2.2 y m).1.symm, hWCommutesG]), exp_fixes_of_ad_zero e (by
    rw [ad_mul_vec_antisymm, ← m, mulVec_mulVec, d.ty.1.mem.2.2.2.1, zero_mulVec, neg_zero]), exp_fixes_of_ad_zero e (by
      simpa only [← mulVec_mulVec, sub_mulVec, one_mulVec, d.cut.2.2.2.2, sub_zero, zero_mulVec] using congrArg (· *ᵥ d.h') k),
    fun p => ?_⟩
  have f := exp_fixes_of_ad_zero e (z := d.h) (by rw [ad_mul_vec_antisymm, mem_weightSpace_iff2.1 p, Int.cast_zero, zero_smul, neg_zero])
  exact ⟨f, mem_centralizer_iff7.2 (by
    rintro _ (rfl | rfl)
    exacts [mem_centralizer_singleton_iff2.1 ((d.ww.2.2 g (mem_lieGroup_of_exponent e)).1 (ext_of_mulVec2 fun z => (mulVec_mulVec _ _ _).symm.trans
      (mem_stabilizer_iff3.1 (exp_fixes_of_ad_zero e (by rw [mulVec_mulVec, k, zero_mulVec])))) f), hWCommutesG])⟩
theorem mem_stabilizers_of_centralizer (a : g ∈ G L ℚ_[l]) (m : g ∈ genericFiberMap {δ.1, w.1}) : g ∈ vecStabilizer d.h ⊓ vecStabilizer d.h' :=
  (d.ww.2.2 g a).2.1 (mem_centralizer_singleton_iff2.2 (mem_centralizer_iff7.1 m _ (Or.inl rfl)))
theorem inv_torus_mulVec_weight {i : ℤ} (m : y ∈ wt L d.x i) : d.t₀⁻¹.1 *ᵥ y = (l : ℚ_[l]) ^ (-(a * i)) • y := by
  rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)), ← mulVec_smul,
    ← d.tt.2.2 i y m, mulVec_mulVec, Units.inv_mul, one_mulVec]
theorem idempotent_commute_ad : d.e * ad L _ d.x = ad L _ d.x * d.e := by
  have k := d.ty.1.mem.2.2.2.1
  have : d.e * ad L _ (d.x - d.e *ᵥ d.x) = 0 := (isUnit_iff_isUnit_det _ |>.2 (killing_det_ne_zero_of_bounds d.ok.1).isUnit).mul_right_eq_zero.1 (by
    rw [← mul_assoc, ← d.ty.1.main_of_bounds.2.1, mul_assoc, ← neg_eq_zero, ← mul_neg, ← ad_transpose_killing, ← mul_assoc, ← transpose_mul, k,
      transpose_zero, zero_mul])
  rw [ad_sub, mul_sub, sub_eq_zero] at this
  rw [ad_sub, sub_mul, sub_eq_zero] at k
  rw [this, k, (d.ty.1.main_of_bounds.2.2 _ (by rw [mulVec_mulVec, d.ty.1.main_of_bounds.1])).1]
theorem exists_bounded_weight_projectors (intervalGrading : GoodReductionBound2) (c : ℕ) : ∃ C : ℕ, ∀ {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {a β : ℕ} {B : Prop} {δ w t : padicGL n l}
    (d : SameWeightHeightLe L l c a β B δ w t), ∃ π : ℤ → SquareMatrix n ℚ_[l], ∑ k ∈ Icc (-2) 2, π k = 1 ∧ ∀ k, RationalPeriodMap (padicVal l) (l ^ (C * β)) (π k) ∧ ∀ y,
      π k *ᵥ y ∈ wt L d.x k ∧ (d.e *ᵥ y = y → d.e *ᵥ π k *ᵥ y = π k *ᵥ y) ∧ ∀ i, y ∈ wt L d.h i → π k *ᵥ y ∈ wt L d.h i := by
  obtain ⟨C, intervalGrading⟩ := intervalGrading c
  refine ⟨C, fun {n L l _ a β B δ w t} d => ?_⟩
  have z := d.ty.1.isBounded_iff2.2.1
  choose π p1 p2 hStep16 using fun k => intervalGrading _ L _ _ _ d.ok.1 d.x (boundedWeights_mono z (by have := d.ok.1.1; omega)) (d.rowSchedule.1 _ (by simp)) {k}
  refine ⟨π, exists_scaled_trace_projection z fun i m y q => ?_, fun k => ⟨pow_mul' (l : ℝ) C β ▸ p2 k, fun y => ⟨weight_induction_of_bounded z (π k *ᵥ · ∈ _)
    (by simp) (fun x y p q => mulVec_add (π k) x y ▸ add_mem p q) (fun j _ y q => ?_) y, fun m => by
      rw [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (idempotent_commute_ad d)).eq, ← mulVec_mulVec, m],
    fun i => mulVec_mem_weightSpace_of_intertwine (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (sub_eq_zero.1 (by
      rw [← ad_bracket_eq_commutator, mem_weightSpace_iff2.1 d.ty.1.isBounded_iff2.2.2.1, Int.cast_zero, zero_smul, ad_zero]))).eq.symm⟩⟩⟩
  · rw [sum_mulVec, sum_eq_single i (fun k _ o => (hStep16 k i y q).2 o.symm) fun o => (o (mem_Icc.2 (by simpa using m))).elim,
      (hStep16 i i y q).1 rfl, one_mulVec]
  · by_cases o : j = k
    · rwa [(hStep16 k j y q).1 o, ← o]
    · rw [(hStep16 k j y q).2 o]; exact zero_mem _
theorem exists_level_constant (hCompat69 : NilpotentExpEstimates) (c : ℕ) : ∃ C : ℕ, ∀ {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {β : ℕ}, withinBounds L (padicVal l) c (l ^ β) →
    (∀ y g, ∀ k ∈ G L ℚ_[l], ExponentVector L y g → ExponentVector L (k⁻¹.1 *ᵥ y) (k⁻¹ * g * k)) ∧
    ∀ y g (j : ℕ), ExponentVector L y g → logT (padicVal l) (l ^ (C * β + j))⁻¹ y → g ∈ congruenceSubgroup3 L (padicVal l) (l ^ j)⁻¹ := by
  obtain ⟨C, hCompat69⟩ := hCompat69 c
  refine ⟨C, fun {n L l _ β} o => ⟨fun y g k m e => (hCompat69 _ L _ _ _ o).2.1 y g k⁻¹ e (mem_G_iff.1 (inv_mem m)).1, fun y g j e p => ?_⟩⟩
  have k : ∀ y g, ExponentVector L y g → logT (padicVal l) (l ^ (C * β + j))⁻¹ y → ExponentVector L (-y) g⁻¹ ∧ RationalPeriodMap (padicVal l) (l ^ j)⁻¹ (g.1 - 1) ∧ RationalPeriodMap (padicVal l) 1 g.1 :=
    fun y g e p => by
      obtain ⟨g, e', a, b⟩ := (hCompat69 _ L _ _ _ o).2.2 y e.1
      obtain rfl := exponent_unique e e'
      have := b _ (by positivity) ((inv_le_one_of_one_le₀ (integerLogHeight _)).trans (integerLogHeight β)) p
      rw [pow_add, mul_inv, ← pow_mul', mul_inv_cancel_left₀ (one_pos.trans_le (integerLogHeight _)).ne'] at this
      exact ⟨a, this, by simpa using (mono46 this (inv_le_one_of_one_le₀ (integerLogHeight j))).add entryBound_one⟩
  exact (mem_width_iff (by positivity)).2 ⟨mem_lieGroup_of_exponent e, ⟨(k y g e p).2.2, (k _ _ (k y g e p).1 (bounded_neg9 p)).2.2⟩, (k y g e p).2.1⟩

end PureShimura2.PadicLevelBounds.NilpotentWeightDecomposition
