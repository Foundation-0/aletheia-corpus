/- Reading edition
Bounds valuations of factorial inverses and nilpotent exponentials, shows exponentials of
negative-weight elements preserve the weight filtration, and combines projector and
exponential estimates to build short bounded unipotent words translating h by any lower
element.
-/

import Mathlib
import P.PureShimura.P.PadicLieGroupUnipotentApproximationFramework
import P.PureShimura.L.LagrangeWeightProjectorBounds
import P.PureShimura.N.NilpotentExponentialUnipotents

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix

section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] (v : Val K)

theorem nat_cast_val_le_one (a : ℕ) : v.ν (a : K) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) v.add7

theorem int_cast_val_le_one2 (a : ℤ) : v.ν (a : K) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simp only [Int.cast_natCast]; exact nat_cast_val_le_one v m
  · simp only [Int.cast_neg, Int.cast_natCast, AbsoluteValue.map_neg]; exact nat_cast_val_le_one v m

theorem killing_det_cast2 (L : LieLattice2 n) : (killingMatrix2 L K).det = (((killingMatrix2 L ℤ).det : ℤ) : K) := (Int.cast_det (killingMatrix2 L ℤ)).symm

theorem one_le_of_within_bounds {c : ℕ} {b : ℝ} (h : withinBounds L v c b) : 1 ≤ b := by
  have h1 := h.2
  have h2 : v.ν ((2 * c).factorial * (killingMatrix2 L K).det) ≤ 1 := by
    rw [killing_det_cast2]; exact_mod_cast int_cast_val_le_one2 v (((2 * c).factorial : ℤ) * (killingMatrix2 L ℤ).det)
  have h3 := v.ν.nonneg ((2 * c).factorial * (killingMatrix2 L K).det)
  rcases le_or_gt b 0 with hb | hb
  · nlinarith
  · nlinarith

theorem inv_dvd_factorial_val_le {c : ℕ} {b : ℝ} (h : withinBounds L v c b) {a : ℕ} (ha : a ∣ (2 * c).factorial) : v.ν ((a : K)⁻¹) ≤ b := by
  obtain ⟨q, hq⟩ := ha
  have h1 := h.2
  rw [hq, killing_det_cast2, Nat.cast_mul, map_mul, map_mul] at h1
  have e1 := nat_cast_val_le_one v (K := K) q
  have e2 := int_cast_val_le_one2 v (K := K) (killingMatrix2 L ℤ).det
  have p0 := v.ν.nonneg (a : K)
  have p1 := v.ν.nonneg (q : K)
  have p2 := v.ν.nonneg (((killingMatrix2 L ℤ).det : ℤ) : K)
  have hb := one_le_of_within_bounds L v h
  have hOneLeBMulValA : 1 ≤ b * v.ν (a : K) := by
    calc 1 ≤ b * (v.ν (a : K) * v.ν (q : K) * v.ν (((killingMatrix2 L ℤ).det : ℤ) : K)) := h1
      _ ≤ b * (v.ν (a : K) * 1 * 1) := by gcongr
      _ = b * v.ν (a : K) := by ring
  have hpos : 0 < v.ν (a : K) := by
    rcases p0.lt_or_eq with p | p
    · exact p
    · rw [← p] at hOneLeBMulValA; simp at hOneLeBMulValA; linarith
  rw [map_inv₀, inv_le_iff_one_le_mul₀ hpos]
  linarith [mul_comm b (v.ν (a : K))]

theorem inv_factorial_val_le {c : ℕ} {b : ℝ} (h : withinBounds L v c b) {i : ℕ} (hi : i ≤ 2 * c) : v.ν ((i.factorial : K)⁻¹) ≤ b :=
  inv_dvd_factorial_val_le L v h (Nat.factorial_dvd_factorial hi)

theorem inv_int_val_le {c : ℕ} {b : ℝ} (h : withinBounds L v c b) {j : ℤ} (h0 : j ≠ 0) (hj : |j| ≤ c) : v.ν ((j : K)⁻¹) ≤ b := by
  have e0 : (j.natAbs : ℤ) = |j| := Int.natCast_natAbs j
  have hd : j.natAbs ∣ (2 * c).factorial := Nat.dvd_factorial (Int.natAbs_pos.2 h0) (by omega)
  have := inv_dvd_factorial_val_le L v h hd
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · simpa using this
  · simpa [inv_neg, AbsoluteValue.map_neg] using this
end

section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K]

theorem smul_mulVec_assoc2 (a : K) (M : SquareMatrix n K) (x : Vec2 n K) : (a • M) *ᵥ x = a • (M *ᵥ x) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem mem_wt_iff4 {H y : Vec2 n K} {i : ℤ} : y ∈ wt L H i ↔ ad L K H *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]

theorem ad_mem_wt_add2 {H x y : Vec2 n K} {i j : ℤ} (hx : x ∈ wt L H i) (hy : y ∈ wt L H j) :
    ad L K x *ᵥ y ∈ wt L H (i + j) := by
  rw [mem_wt_iff4] at *
  rw [PureShimura2.L.base_scale_input (L := L), hx, hy, PureShimura2.L.ad_smul, smul_mulVec_assoc2, mulVec_smul, ← add_smul]
  push_cast; rfl

theorem lo_mono (H : Vec2 n K) {i j : ℤ} (h : i ≤ j) : lo L H i ≤ lo L H j :=
  iSup₂_mono' fun k hk => ⟨k, hk.trans h, le_rfl⟩

theorem wt_le_lo (H : Vec2 n K) (i : ℤ) : wt L H i ≤ lo L H i := le_iSup₂_of_le i le_rfl le_rfl

def adRight (y : Vec2 n K) : Vec2 n K →ₗ[K] Vec2 n K where
  toFun x := ad L K x *ᵥ y
  map_add' a b := by simp [PureShimura2.L.ad_add, add_mulVec]
  map_smul' a b := by simp [PureShimura2.L.ad_smul, smul_mulVec_assoc2]

theorem ad_mem_lo_add {H x y : Vec2 n K} {i j : ℤ} (hx : x ∈ lo L H i) (hy : y ∈ lo L H j) :
    ad L K x *ᵥ y ∈ lo L H (i + j) := by
  have key : ∀ k ≤ i, ∀ x ∈ wt L H k, ad L K x *ᵥ y ∈ lo L H (i + j) := by
    intro k hk x hx
    have : lo L H j ≤ (lo L H (i + j)).comap ((ad L K x).mulVecLin) := by
      refine iSup₂_le fun l hl => ?_
      intro z hz
      exact lo_mono L H (by omega : k + l ≤ i + j) (wt_le_lo L H _ (ad_mem_wt_add2 L hx hz))
    exact this hy
  have : lo L H i ≤ (lo L H (i + j)).comap (adRight L y) := iSup₂_le fun k hk z hz => key k hk z hz
  exact this hx

theorem wt_neg_eq (H : Vec2 n K) (i : ℤ) : wt L (-H) i = wt L H (-i) := by
  ext y
  rw [mem_wt_iff4, mem_wt_iff4, PureShimura2.L.ad_neg, Matrix.neg_mulVec, Int.cast_neg, neg_smul, neg_eq_iff_eq_neg]

theorem spectrum_bound_neg {c : ℕ} {H : Vec2 n K} (h : residualTerm2 L c H) : residualTerm2 L c (-H) := by
  refine eq_top_iff.2 (h.symm.le.trans (iSup₂_le fun i hi => ?_))
  have : wt L H i = wt L (-H) (-i) := by rw [wt_neg_eq, neg_neg]
  rw [this]
  exact le_iSup₂_of_le (-i) (by simp only [Set.mem_Icc] at hi ⊢; omega) le_rfl

theorem matrix_ext {A B : SquareMatrix n K} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by simpa using h x)

variable [CharZero K]

theorem wt_independent (H : Vec2 n K) : iSupIndep (wt L H) :=
  (Module.End.eigenspaces_iSupIndep (ad L K H).mulVecLin).comp Int.cast_injective

theorem eq_zero_of_wt_mem_lo_pred {H x : Vec2 n K} {i : ℤ} (h1 : x ∈ wt L H i) (h2 : x ∈ lo L H (i - 1)) : x = 0 := by
  have d := (wt_independent L H).disjoint_biSup (x := i) (y := {j | j ≤ i - 1}) (by simp)
  exact (Submodule.disjoint_def.1 d) x h1 h2

theorem wt_eq_bot_outside {c : ℕ} {H : Vec2 n K} (hz : residualTerm2 L c H) {k : ℤ} (hk : k ∉ Set.Icc (-c : ℤ) c) : wt L H k = ⊥ := by
  have d := (wt_independent L H).disjoint_biSup hk
  rw [show (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L H i) = ⊤ from hz, disjoint_top] at d
  exact d

theorem lo_eq_bot_below {c : ℕ} {H : Vec2 n K} (hz : residualTerm2 L c H) {j : ℤ} (hj : j < -c) : lo L H j = ⊥ := by
  refine eq_bot_iff.2 (iSup₂_le fun k hk => ?_)
  rw [wt_eq_bot_outside L hz (by simp only [Set.mem_Icc]; omega)]

theorem lo_eq_top_at_bound {c : ℕ} {H : Vec2 n K} (hz : residualTerm2 L c H) : lo L H c = ⊤ :=
  eq_top_iff.2 (hz.symm.le.trans (iSup₂_le fun i hi => le_iSup₂_of_le i hi.2 le_rfl))

theorem ad_pow_lowers_filtration {H y : Vec2 n K} (hy : y ∈ lo L H (-1)) (k : ℕ) {x : Vec2 n K} {l : ℤ} (hx : x ∈ lo L H l) :
    (ad L K y ^ k) *ᵥ x ∈ lo L H (l - k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    have := ad_mem_lo_add L hy ih
    convert this using 2; push_cast; ring

theorem ad_pow_nilpotent {c : ℕ} {H y : Vec2 n K} (hz : residualTerm2 L c H) (hy : y ∈ lo L H (-1)) : ad L K y ^ (2 * c + 1) = 0 := by
  refine matrix_ext fun x => ?_
  have hx : x ∈ lo L H c := by rw [lo_eq_top_at_bound L hz]; trivial
  have := ad_pow_lowers_filtration L hy (2 * c + 1) hx
  rw [lo_eq_bot_below L hz (by push_cast; omega)] at this
  simpa using this
end

section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem rat_smul_mulVec (q : ℚ) (M : SquareMatrix n K) (x : Vec2 n K) : (q • M) *ᵥ x = (q : K) • (M *ᵥ x) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Rat.smul_def, mul_assoc]

theorem sum_mulVec3 {ι : Type} (s : Finset ι) (M : ι → SquareMatrix n K) (x : Vec2 n K) :
    (∑ i ∈ s, M i) *ᵥ x = ∑ i ∈ s, M i *ᵥ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, ih]

theorem exp_sub_one_eq_sum {A : SquareMatrix n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) :
    IsNilpotent.exp A - 1 = ∑ i ∈ Finset.range (N - 1), ((i + 1).factorial : ℚ)⁻¹ • A ^ (i + 1) := by
  rw [IsNilpotent.exp_eq_sum hN]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ', Nat.add_sub_cancel]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, add_sub_cancel_right]

theorem exp_sub_one_mulVec_mem {A : SquareMatrix n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) {W W' : Submodule K (Vec2 n K)}
    (hW : ∀ i : ℕ, ∀ x ∈ W, A ^ (i + 1) *ᵥ x ∈ W') {x : Vec2 n K} (hx : x ∈ W) : (IsNilpotent.exp A - 1) *ᵥ x ∈ W' := by
  rw [exp_sub_one_eq_sum hN h1, sum_mulVec3]
  exact Submodule.sum_mem _ fun i _ => by rw [rat_smul_mulVec]; exact W'.smul_mem _ (hW i x hx)

omit [CharZero K] in
theorem matrix_bound_mono {ι κ : Type} {A : Matrix ι κ K} {r s : ℝ} (h : RationalPeriodMap v r A) (hs : r ≤ s) : RationalPeriodMap v s A :=
  fun i j => (h i j).trans hs

omit [CharZero K] in
theorem vec_bound_mono {ι : Type} {x : ι → K} {r s : ℝ} (h : logT v r x) (hs : r ≤ s) : logT v s x :=
  fun i => (h i).trans hs

omit [CharZero K] in
theorem matrix_bound_pow {A : SquareMatrix n K} {R : ℝ} (h : RationalPeriodMap v R A) (h0 : 0 ≤ R) (i : ℕ) : RationalPeriodMap v (R ^ i) (A ^ i) := by
  induction i with
  | zero => simpa using (entryBound_one : RationalPeriodMap v 1 (1 : SquareMatrix n K))
  | succ i ih => rw [pow_succ, pow_succ]; exact ih.mul h (pow_nonneg h0 i) h0

theorem exp_sub_one_bound {A : SquareMatrix n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) {R B b : ℝ} (hA : RationalPeriodMap v R A) (h0 : 0 ≤ R)
    (hRLeB : R ≤ B) (hB : 1 ≤ B) (hb : 0 ≤ b) (hf : ∀ i, i < N → v.ν ((i.factorial : K)⁻¹) ≤ b) :
    RationalPeriodMap v (b * B ^ N * R) (IsNilpotent.exp A - 1) := by
  rw [exp_sub_one_eq_sum hN h1]
  intro j k
  rw [Matrix.sum_apply]
  refine nu_sum_le _ (mul_nonneg (mul_nonneg hb (pow_nonneg (by linarith) _)) h0) fun i hi => ?_
  have hi' : i + 1 < N := by simp at hi; omega
  rw [Matrix.smul_apply, Rat.smul_def, map_mul]
  have e1 : v.ν (((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K)) ≤ b := by push_cast; exact hf _ hi'
  have e2 := matrix_bound_pow v hA h0 (i + 1) j k
  have hRPowSuccLe : R ^ (i + 1) ≤ B ^ N * R := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ h0 hRLeB i).trans (pow_le_pow_right₀ hB (by omega))) h0
  calc _ ≤ b * R ^ (i + 1) := mul_le_mul e1 e2 (v.ν.nonneg _) hb
    _ ≤ b * (B ^ N * R) := by gcongr
    _ = _ := by ring

omit [CharZero K] in
theorem ad_bound_of_vec_bound {y : Vec2 n K} {R : ℝ} (h : logT v R y) (h0 : 0 ≤ R) : RationalPeriodMap v R (ad L K y) := by
  intro j k
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine nu_sum_le _ h0 fun i _ => ?_
  rw [map_mul]
  calc _ ≤ R * 1 := mul_le_mul (h i) (int_cast_val_le_one2 v _) (v.ν.nonneg _) h0
    _ = R := mul_one R
end

section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem ad_pow_mem_subalgebra {V : Submodule K (Vec2 n K)} (hV : Lie.Sub L V) {y : Vec2 n K} (hy : y ∈ V) (k : ℕ) {x : Vec2 n K}
    (hx : x ∈ V) : (ad L K y ^ k) *ᵥ x ∈ V := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hV y hy _ ih

theorem mulVec_eq_add_sub_one (g : GL (Fin n) K) (x : Vec2 n K) : g.1 *ᵥ x = x + (g.1 - 1) *ᵥ x := by
  rw [sub_mulVec, one_mulVec, add_sub_cancel]

theorem exp_mem_subalgebra2 {c : ℕ} {V : Submodule K (Vec2 n K)} (hV : Lie.Sub L V) {H y : Vec2 n K} (hz : residualTerm2 L c H)
    (hy : y ∈ V ⊓ lo L H (-1)) {g : GL (Fin n) K} (hg : ExponentVector L y g) {x : Vec2 n K} (hx : x ∈ V) : g.1 *ᵥ x ∈ V := by
  rw [mulVec_eq_add_sub_one, hg.2]
  exact V.add_mem hx (exp_sub_one_mulVec_mem (ad_pow_nilpotent L hz hy.2) (by omega) (fun i x hx => ad_pow_mem_subalgebra L hV hy.1 _ hx) hx)

theorem exp_sub_mem_lo_pred {c : ℕ} {H y : Vec2 n K} (hz : residualTerm2 L c H) (hy : y ∈ lo L H (-1)) {g : GL (Fin n) K} (hg : ExponentVector L y g)
    {i : ℤ} {x : Vec2 n K} (hx : x ∈ lo L H i) : g.1 *ᵥ x - x ∈ lo L H (i - 1) := by
  rw [mulVec_eq_add_sub_one, add_sub_cancel_left, hg.2]
  refine exp_sub_one_mulVec_mem (ad_pow_nilpotent L hz hy) (by omega) (W := lo L H i) (fun k x hx => ?_) hx
  exact lo_mono L H (by push_cast; omega) (ad_pow_lowers_filtration L hy (k + 1) hx)

theorem exp_mem_lo {c : ℕ} {H y : Vec2 n K} (hz : residualTerm2 L c H) (hy : y ∈ lo L H (-1)) {g : GL (Fin n) K} (hg : ExponentVector L y g)
    {i : ℤ} {x : Vec2 n K} (hx : x ∈ lo L H i) : g.1 *ᵥ x ∈ lo L H i := by
  have := lo_mono L H (by omega : i - 1 ≤ i) (exp_sub_mem_lo_pred L hz hy hg hx)
  simpa using (lo L H i).add_mem hx this

theorem exp_neg_inv {y : Vec2 n K} {g : GL (Fin n) K} (hg : ExponentVector L y g) : ExponentVector L (-y) g⁻¹ := by
  have hn : IsNilpotent (ad L K (-y)) := by rw [PureShimura2.L.ad_neg]; exact hg.1.neg
  refine ⟨hn, Units.inv_eq_of_mul_eq_one_right ?_⟩
  rw [hg.2, PureShimura2.L.ad_neg, ← IsNilpotent.exp_add_of_commute (Commute.neg_right (Commute.refl _)) hg.1 hg.1.neg,
    add_neg_cancel, IsNilpotent.exp_zero]

variable (c : ℕ) (V : Submodule K (Vec2 n K)) (H : Vec2 n K)
def IsLowerUnipotentWord (r : ℝ) (s : List (GL (Fin n) K)) : Prop := ∀ g ∈ s, ∃ y ∈ V ⊓ lo L H (-1), logT v r y ∧ ExponentVector L y g
variable {c V H}

theorem word_prod_mem_sub (hV : Lie.Sub L V) (hz : residualTerm2 L c H) {r : ℝ} {s : List (GL (Fin n) K)} (hs : IsLowerUnipotentWord L v V H r s)
    {x : Vec2 n K} (hx : x ∈ V) : s.prod.1 *ᵥ x ∈ V := by
  induction s generalizing x with
  | nil => simpa using hx
  | cons g s ih =>
    obtain ⟨y, hy, -, hg⟩ := hs g (by simp)
    rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec]
    exact exp_mem_subalgebra2 L hV hz hy hg (ih (fun g' h' => hs g' (by simp [h'])) hx)

theorem word_prod_sub_mem_lo_pred (hz : residualTerm2 L c H) {r : ℝ} {s : List (GL (Fin n) K)} (hs : IsLowerUnipotentWord L v V H r s) {i : ℤ}
    {x : Vec2 n K} (hx : x ∈ lo L H i) : s.prod.1 *ᵥ x - x ∈ lo L H (i - 1) := by
  induction s with
  | nil => simp
  | cons g s ih =>
    obtain ⟨y, hy, -, hg⟩ := hs g (by simp)
    have ih' := ih (fun g' h' => hs g' (by simp [h']))
    rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec]
    have e : g.1 *ᵥ (s.prod.1 *ᵥ x) - x = g.1 *ᵥ (s.prod.1 *ᵥ x - x) + (g.1 *ᵥ x - x) := by
      rw [mulVec_sub]; abel
    rw [e]
    exact (lo L H (i - 1)).add_mem (exp_mem_lo L hz hy.2 hg ih') (exp_sub_mem_lo_pred L hz hy.2 hg hx)

theorem word_prod_mem_unipotent {r : ℝ} {s : List (GL (Fin n) K)} (hs : IsLowerUnipotentWord L v V H r s) : s.prod ∈ generatedGroup L K :=
  (generatedGroup L K).list_prod_mem fun g hg => Subgroup.subset_closure (by
    obtain ⟨y, -, -, e⟩ := hs g hg; exact ⟨y, e⟩)

theorem word_inv_reverse {r : ℝ} {s : List (GL (Fin n) K)} (hs : IsLowerUnipotentWord L v V H r s) :
    IsLowerUnipotentWord L v V H r (s.map (·⁻¹)).reverse := by
  intro g hg
  simp only [List.mem_reverse, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  obtain ⟨y, hy, hl, he⟩ := hs g' hg'
  refine ⟨-y, ⟨V.neg_mem hy.1, (lo L H (-1)).neg_mem hy.2⟩, fun i => ?_, exp_neg_inv L he⟩
  simpa [AbsoluteValue.map_neg] using hl i

theorem word_prod_sub_one_bound (hz : residualTerm2 L c H) {b r : ℝ} (hValBound14 : withinBounds L v c b) (h0 : 0 ≤ r) (hr : r ≤ b) {s : List (GL (Fin n) K)}
    (hs : IsLowerUnipotentWord L v V H r s) : RationalPeriodMap v (b ^ ((2 * c + 3) * s.length) * r) (s.prod.1 - 1) := by
  have hb := one_le_of_within_bounds L v hValBound14
  induction s with
  | nil => intro i j; simpa using h0
  | cons g s ih =>
    obtain ⟨y, hy, hl, hg⟩ := hs g (by simp)
    have ih' := ih (fun g' h' => hs g' (by simp [h']))
    have e1 : RationalPeriodMap v (b * b ^ (2 * c + 1) * r) (g.1 - 1) := by
      rw [hg.2]
      exact exp_sub_one_bound v (ad_pow_nilpotent L hz hy.2) (by omega) (ad_bound_of_vec_bound L v hl h0) h0 hr hb (by linarith)
        (fun i hi => inv_factorial_val_le L v hValBound14 (by omega))
    have e2 : RationalPeriodMap v (b ^ (2 * c + 3)) g.1 := by
      have : g.1 = (g.1 - 1) + 1 := by abel
      rw [this]
      refine RationalPeriodMap.add (matrix_bound_mono v e1 ?_) (matrix_bound_mono v entryBound_one ?_)
      · calc b * b ^ (2 * c + 1) * r ≤ b * b ^ (2 * c + 1) * b := by gcongr
          _ = b ^ (2 * c + 3) := by ring
      · exact one_le_pow₀ hb
    rw [List.prod_cons, Units.val_mul, List.length_cons]
    have e : g.1 * s.prod.1 - 1 = g.1 * (s.prod.1 - 1) + (g.1 - 1) := by noncomm_ring
    rw [e]
    have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
    refine RationalPeriodMap.add (matrix_bound_mono v (e2.mul ih' (by linarith [hp (2 * c + 3)]) (mul_nonneg (pow_nonneg (by linarith) _) h0)) ?_)
      (matrix_bound_mono v e1 ?_)
    · apply le_of_eq; rw [show (2 * c + 3) * (s.length + 1) = (2 * c + 3) + (2 * c + 3) * s.length by ring, pow_add]; ring
    · rw [show b * b ^ (2 * c + 1) = b ^ (2 * c + 2) by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by have := Nat.zero_le s.length; nlinarith)) h0

theorem eq_one_of_unipotent_fix {c : ℕ} {H : Vec2 n K} (hz : residualTerm2 L c H) {w : GL (Fin n) K} (hm : PureShimura2.L.harm L w.1) (hH : w.1 *ᵥ H = H)
    (hl : ∀ i x, x ∈ lo L H i → w.1 *ᵥ x - x ∈ lo L H (i - 1)) : w = 1 := by
  have key : ∀ i, wt L H i ≤ LinearMap.ker (w.1.mulVecLin - LinearMap.id) := by
    intro i x hx
    have h1 : w.1 *ᵥ x ∈ wt L H i := by
      rw [mem_wt_iff4] at hx ⊢
      have := congrArg (· *ᵥ x) (hm H)
      simp only [← mulVec_mulVec, hH] at this
      rw [← this, hx, mulVec_smul]
    have h2 := eq_zero_of_wt_mem_lo_pred L ((wt L H i).sub_mem h1 hx) (hl i x (wt_le_lo L H i hx))
    simpa [sub_eq_zero] using h2
  have : (⊤ : Submodule K (Vec2 n K)) ≤ LinearMap.ker (w.1.mulVecLin - LinearMap.id) :=
    hz.symm.le.trans (iSup₂_le fun i _ => key i)
  refine Units.ext (matrix_ext fun x => ?_)
  have := this (Submodule.mem_top (x := x))
  simpa [sub_eq_zero] using this
end

section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem ad_pow_mem_lo_shift {H y : Vec2 n K} {j : ℤ} (hy : y ∈ lo L H j) (k : ℕ) {x : Vec2 n K} {l : ℤ} (hx : x ∈ lo L H l) :
    (ad L K y ^ k) *ᵥ x ∈ lo L H (l + k * j) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    have := ad_mem_lo_add L hy ih
    convert this using 2; push_cast; ring

theorem exp_sub_one_of_ad_sq_zero {A : SquareMatrix n K} {N : ℕ} (hN : A ^ N = 0) (h2 : 2 ≤ N) {x z : Vec2 n K} (h1 : A *ᵥ x = z)
    (hz : A *ᵥ z = 0) : (IsNilpotent.exp A - 1) *ᵥ x = z := by
  rw [exp_sub_one_eq_sum hN (by omega), sum_mulVec3]
  obtain ⟨M, hM⟩ : ∃ M, N - 1 = M + 1 := ⟨N - 2, by omega⟩
  rw [hM, Finset.sum_range_succ']
  have : ∀ i ∈ Finset.range M, (((i + 1 + 1).factorial : ℚ)⁻¹ • A ^ (i + 1 + 1)) *ᵥ x = 0 := by
    intro i _
    rw [rat_smul_mulVec, pow_succ, ← mulVec_mulVec, h1, pow_succ, ← mulVec_mulVec, hz, mulVec_zero, smul_zero]
  rw [Finset.sum_eq_zero this, zero_add, rat_smul_mulVec]
  simp [h1]

theorem proj_single_weight_lo {H : Vec2 n K} {π : SquareMatrix n K} {j : ℤ}
    (hπ : ∀ i, ∀ y ∈ wt L H i, (i ∈ ({j} : Set ℤ) → π *ᵥ y = y) ∧ (i ∉ ({j} : Set ℤ) → π *ᵥ y = 0))
    {e : Vec2 n K} (he : e ∈ lo L H j) : π *ᵥ e ∈ wt L H j ∧ e - π *ᵥ e ∈ lo L H (j - 1) := by
  let W : Submodule K (Vec2 n K) := (wt L H j).comap π.mulVecLin ⊓ (lo L H (j - 1)).comap (1 - π).mulVecLin
  have key : lo L H j ≤ W := by
    refine iSup₂_le fun l hl x hx => ?_
    simp only [W, Submodule.mem_inf, Submodule.mem_comap, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec]
    rcases hl.lt_or_eq with hl | hl
    · rw [(hπ l x hx).2 (by simp; omega)]
      exact ⟨Submodule.zero_mem _, by simpa using lo_mono L H (by omega) (wt_le_lo L H l hx)⟩
    · subst hl
      rw [(hπ l x hx).1 (Set.mem_singleton _)]; exact ⟨hx, by simp⟩
  have := key he
  simp only [W, Submodule.mem_inf, Submodule.mem_comap, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec] at this
  exact this

theorem adjoin_mulVec_mem {V : Submodule K (Vec2 n K)} {A π : SquareMatrix n K} (hA : ∀ x ∈ V, A *ᵥ x ∈ V)
    (hπ : π ∈ Algebra.adjoin ℚ {A}) {x : Vec2 n K} (hx : x ∈ V) : π *ᵥ x ∈ V := by
  induction hπ using Algebra.adjoin_induction generalizing x with
  | mem a ha => rw [Set.mem_singleton_iff.1 ha]; exact hA x hx
  | algebraMap q => rw [Algebra.algebraMap_eq_smul_one, rat_smul_mulVec, one_mulVec]; exact V.smul_mem _ hx
  | add a b _ _ iha ihb => rw [add_mulVec]; exact V.add_mem (iha hx) (ihb hx)
  | mul a b _ _ iha ihb => rw [← mulVec_mulVec]; exact iha (ihb hx)

omit [CharZero K] in
theorem vec_bound_neg {x : Vec2 n K} {r : ℝ} (h : logT v r x) : logT v r (-x) := fun i => by
  simpa [AbsoluteValue.map_neg] using h i

omit [CharZero K] in
theorem vec_bound_sub {x y : Vec2 n K} {r : ℝ} (hx : logT v r x) (hy : logT v r y) : logT v r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add (vec_bound_neg v hy)

omit [CharZero K] in
theorem vec_bound_smul {a : K} {x : Vec2 n K} {s r : ℝ} (ha : v.ν a ≤ s) (h : logT v r x) (hs : 0 ≤ s) :
    logT v (s * r) (a • x) := fun i => by
  rw [Pi.smul_apply, smul_eq_mul, map_mul]; exact mul_le_mul ha (h i) (v.ν.nonneg _) hs

theorem word_bound_mono {V : Submodule K (Vec2 n K)} {H : Vec2 n K} {r r' : ℝ} {s : List (GL (Fin n) K)}
    (hs : IsLowerUnipotentWord L v V H r s) (h : r ≤ r') : IsLowerUnipotentWord L v V H r' s := fun g hg => by
  obtain ⟨y, hy, hl, he⟩ := hs g hg; exact ⟨y, hy, vec_bound_mono v hl h, he⟩

def stepExponent (c baseExp d : ℕ) : ℕ := 3 + (2 + baseExp + d) * (2 * c + 1) + baseExp + 2 * d
def iteratedExponent (c baseExp k : ℕ) : ℕ := (stepExponent c baseExp)^[k] 0
end

section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem exists_word_translating_h {c baseExp : ℕ} {b r : ℝ} (hValBound14 : withinBounds L v c b) {V : Submodule K (Vec2 n K)} (hV : Lie.Sub L V)
    {h : Vec2 n K} (hz : residualTerm2 L c (-h)) (hInvariant19 : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V)
    (hGroupEstimate : ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad L K (-h)}, RationalPeriodMap v (b ^ baseExp) π ∧
      ∀ i, ∀ y ∈ wt L (-h) i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = 0))
    (h0 : 0 ≤ r) (hr : r ≤ b) {m : Vec2 n K} (hm : m ∈ V ⊓ lo L (-h) (-1)) (hValm : logT v r m) :
    ∃ s : List (GL (Fin n) K), s.length = c ∧ IsLowerUnipotentWord L v V (-h) (b ^ (1 + baseExp + iteratedExponent c baseExp c) * r) s ∧
      s.prod.1 *ᵥ h = h + m := by
  have hb := one_le_of_within_bounds L v hValBound14
  have hc : 2 ≤ c := by have := hValBound14.1; omega
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have hF : ∀ d, d ≤ stepExponent c baseExp d := fun d => by unfold stepExponent; omega
  have hDs : ∀ k, iteratedExponent c baseExp (k + 1) = stepExponent c baseExp (iteratedExponent c baseExp k) := fun k => by
    simp only [iteratedExponent, Function.iterate_succ_apply']
  have hExponentLe : ∀ k ≤ c, iteratedExponent c baseExp k ≤ iteratedExponent c baseExp c := fun k hk =>
    (monotone_nat_of_le_succ fun k => by rw [hDs]; exact hF _) hk
  have inv : ∀ k, k ≤ c → ∃ s : List (GL (Fin n) K), ∃ e, s.length = k ∧
      IsLowerUnipotentWord L v V (-h) (b ^ (1 + baseExp + iteratedExponent c baseExp c) * r) s ∧ e ∈ V ∧ e ∈ lo L (-h) (-(k : ℤ) - 1) ∧
      logT v (b ^ iteratedExponent c baseExp k * r) e ∧ s.prod.1 *ᵥ h = h + m - e := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], m, rfl, fun g hg => by simp at hg, hm.1, by simpa using hm.2, by simpa [iteratedExponent] using hValm, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨s, e, hs1, hsMem12, he1, heMem5, hInductionAux, hFinal30⟩ := ih (by omega)
      set j : ℤ := -(k : ℤ) - 1 with hj
      obtain ⟨π, hPiValue, hPiAux, hPiSpec3⟩ := hGroupEstimate {j}
      have hPiMulVecMem : π *ᵥ e ∈ V := adjoin_mulVec_mem hInvariant19 hPiValue he1
      obtain ⟨hPiActionAux, hPiActionSpec⟩ := proj_single_weight_lo L hPiSpec3 heMem5
      have hPiMulVecHeight : logT v (b ^ baseExp * (b ^ iteratedExponent c baseExp k * r)) (π *ᵥ e) :=
        hPiAux.mul_vec_eq_of_cm_fixed_torsion hInductionAux (hp0 _) (mul_nonneg (hp0 _) h0)
      have hj0 : j ≠ 0 := by omega
      have hValInvJLe : v.ν ((j : K)⁻¹) ≤ b := inv_int_val_le L v hValBound14 hj0 (abs_le.2 ⟨by omega, by omega⟩)
      set p := π *ᵥ e with hpDef
      set y : Vec2 n K := (j : K)⁻¹ • p with hyDef2
      have hJCastNe : (j : K) ≠ 0 := Int.cast_ne_zero.2 hj0
      have hJSmulY : (j : K) • y = p := by rw [hyDef2, smul_smul, mul_inv_cancel₀ hJCastNe, one_smul]
      have hyw : y ∈ wt L (-h) j := (wt L (-h) j).smul_mem _ hPiActionAux
      have hyv : y ∈ V := V.smul_mem _ hPiMulVecMem
      have hYMemLo : y ∈ lo L (-h) (-1) := lo_mono L (-h) (by omega) (wt_le_lo L (-h) j hyw)
      set degreeBound := iteratedExponent c baseExp k
      set heightBound : ℝ := b ^ (1 + baseExp + degreeBound) * r with hR3
      have hYHeight : logT v heightBound y := by
        have := vec_bound_smul v hValInvJLe hPiMulVecHeight (by linarith)
        refine vec_bound_mono v this (le_of_eq ?_)
        rw [hR3, pow_add, pow_add, pow_one]; ring
      have hN := ad_pow_nilpotent L hz hYMemLo
      let g : GL (Fin n) K := (IsNilpotent.isUnit_exp ⟨2 * c + 1, hN⟩).unit
      have hg : ExponentVector L y g := ⟨⟨2 * c + 1, hN⟩, IsUnit.unit_spec _⟩
      have hyh : ad L K y *ᵥ h = p := by
        rw [PureShimura2.L.ad_mul_vec_antisymm, ← Matrix.neg_mulVec, ← PureShimura2.L.ad_neg, (mem_wt_iff4 L).1 hyw, hJSmulY]
      have hyp : ad L K y *ᵥ p = 0 := by rw [← hJSmulY, mulVec_smul, PureShimura2.L.ad_mulVec_self, smul_zero]
      have hgh : (g.1 - 1) *ᵥ h = p := by rw [hg.2]; exact exp_sub_one_of_ad_sq_zero hN (by omega) hyh hyp
      have hSubMemLo : m - e ∈ lo L (-h) (-1) :=
        (lo L (-h) (-1)).sub_mem hm.2 (lo_mono L (-h) (by omega) heMem5)
      have hX : (g.1 - 1) *ᵥ (m - e) ∈ lo L (-h) (j - 1) := by
        rw [hg.2]
        refine exp_sub_one_mulVec_mem hN (by omega) (W := lo L (-h) (-1)) (fun i x hx => ?_) hSubMemLo
        refine lo_mono L (-h) ?_ (ad_pow_mem_lo_shift L (wt_le_lo L (-h) j hyw) (i + 1) hx)
        push_cast
        have : (0 : ℤ) ≤ i := by positivity
        nlinarith
      have hActionDiffMemV : (g.1 - 1) *ᵥ (m - e) ∈ V := by
        rw [sub_mulVec, one_mulVec]
        have hSubMemV : m - e ∈ V := V.sub_mem hm.1 he1
        exact V.sub_mem (exp_mem_subalgebra2 L hV hz ⟨hyv, hYMemLo⟩ hg hSubMemV) hSubMemV
      set B : ℝ := b ^ (2 + baseExp + degreeBound) with hB
      have hRLeB : heightBound ≤ B := by
        rw [hR3, hB, show 2 + baseExp + degreeBound = (1 + baseExp + degreeBound) + 1 by ring, pow_succ]
        exact mul_le_mul_of_nonneg_left (by linarith) (hp0 _)
      have hgb : RationalPeriodMap v (b * B ^ (2 * c + 1) * heightBound) (g.1 - 1) := by
        rw [hg.2]
        exact exp_sub_one_bound v hN (by omega) (ad_bound_of_vec_bound L v hYHeight (mul_nonneg (hp0 _) h0)) (mul_nonneg (hp0 _) h0)
          hRLeB (hp _) (by linarith) (fun i hi => inv_factorial_val_le L v hValBound14 (by omega))
      have hDiffBound3 : logT v (b ^ degreeBound * r) (m - e) :=
        vec_bound_sub v (vec_bound_mono v hValm (by nlinarith [hp degreeBound])) hInductionAux
      have hGroupBound := hgb.mul_vec_eq_of_cm_fixed_torsion hDiffBound3 (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by rw [hB]; exact hp0 _) _))
        (mul_nonneg (hp0 _) h0)) (mul_nonneg (hp0 _) h0)
      set F := stepExponent c baseExp degreeBound with hFDef
      have hPowMulRLe : b ^ degreeBound * r ≤ b ^ F * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (hF _)) h0
      have hNestedPowMulRLe : b ^ baseExp * (b ^ degreeBound * r) ≤ b ^ F * r := by
        rw [← mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by rw [hFDef]; unfold stepExponent; omega)) h0
      have hProductLePowMulR : b * B ^ (2 * c + 1) * heightBound * (b ^ degreeBound * r) ≤ b ^ F * r := by
        have : b * B ^ (2 * c + 1) * heightBound * (b ^ degreeBound * r) ≤ b * B ^ (2 * c + 1) * heightBound * (b ^ degreeBound * b) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (hp0 _))
            (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by rw [hB]; exact hp0 _) _)) (mul_nonneg (hp0 _) h0))
        refine this.trans (le_of_eq ?_)
        rw [hB, hR3, hFDef]; unfold stepExponent
        rw [← pow_mul]
        ring
      refine ⟨g :: s, e - p - (g.1 - 1) *ᵥ (m - e), by simp [hs1], ?_, ?_, ?_, ?_, ?_⟩
      · intro g' hg'
        rcases List.mem_cons.1 hg' with rfl | hg'
        · exact ⟨y, ⟨hyv, hYMemLo⟩, vec_bound_mono v hYHeight (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hb (by have := hExponentLe k (by omega); omega)) h0), hg⟩
        · exact hsMem12 g' hg'
      · exact V.sub_mem (V.sub_mem he1 hPiMulVecMem) hActionDiffMemV
      · have e0 : (-((k + 1 : ℕ) : ℤ) - 1) = j - 1 := by rw [hj]; push_cast; ring
        rw [e0]
        exact (lo L (-h) (j - 1)).sub_mem hPiActionSpec hX
      · rw [hDs]
        exact vec_bound_sub v (vec_bound_sub v (vec_bound_mono v hInductionAux hPowMulRLe) (vec_bound_mono v hPiMulVecHeight hNestedPowMulRLe)) (vec_bound_mono v hGroupBound hProductLePowMulR)
      · rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec, hFinal30, mulVec_eq_add_sub_one,
          show h + m - e = h + (m - e) by abel, mulVec_add, hgh]
        abel
  obtain ⟨s, e, hs1, hsMem12, -, heMem5, -, hFinal30⟩ := inv c le_rfl
  rw [lo_eq_bot_below L hz (by omega : -(c : ℤ) - 1 < -c), Submodule.mem_bot] at heMem5
  exact ⟨s, hs1, hsMem12, by rw [hFinal30, heMem5, sub_zero]⟩
end

theorem unipotent_word_reach_of_estimates (hG : GoodReductionBound2) (hE : NilpotentExpEstimates) : UnipotentWordTranslation := by
  intro c
  obtain ⟨baseExp, hGBound⟩ := hG c
  obtain ⟨exponent, hCE⟩ := hE c
  refine ⟨max (1 + baseExp + iteratedExponent c baseExp c) ((2 * c + 3) * c), ?_⟩
  intro n L K _ _ v b hValBound14 V h r hz hh hV hGroupInput h0 hr
  have hb := one_le_of_within_bounds L v hValBound14
  have hz' := spectrum_bound_neg L hz
  have hInvariant19 : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V := fun x hx => by
    rw [PureShimura2.L.ad_neg, Matrix.neg_mulVec]; exact V.neg_mem (hV h hGroupInput x hx)
  have hGroupEstimate := hGBound n L K v b hValBound14 (-h) hz' (vec_bound_neg v hh)
  obtain ⟨hGroupEstimate2, -, -⟩ := hCE n L K v b hValBound14
  refine ⟨fun m hm hValm => ?_, fun u hu => ?_⟩
  · obtain ⟨s, hs1, hsMem12, hSSpec⟩ := exists_word_translating_h L v hValBound14 hV hz' hInvariant19 hGroupEstimate h0 hr hm hValm
    exact ⟨s.prod, ⟨s, hs1.le, rfl, word_bound_mono L v hsMem12
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (le_max_left _ _)) h0)⟩, hSSpec⟩
  obtain ⟨s, hs1, rfl, hsMem12⟩ := hu
  have hSBound : IsLowerUnipotentWord L v V (-h) r s := hsMem12
  have hinv : IsLowerUnipotentWord L v V (-h) r (s.map (·⁻¹)).reverse := word_inv_reverse L v hSBound
  have hpi : s.prod⁻¹ = ((s.map (·⁻¹)).reverse).prod := List.prod_inv_reverse s
  refine ⟨word_prod_mem_unipotent L v hSBound, ?_, ⟨(s.map (·⁻¹)).reverse, by simpa using hs1, hpi, hinv⟩, ?_,
    fun i y hy => word_prod_sub_mem_lo_pred L v hz' hSBound hy, ?_⟩
  · refine matrix_bound_mono v (word_prod_sub_one_bound L v hz' hValBound14 h0 hr hSBound) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb ((Nat.mul_le_mul_left _ hs1).trans (le_max_right _ _))) h0)
  · refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => word_prod_mem_sub L v hV hz' hSBound hx) fun x hx => ?_
    refine Submodule.mem_map.2 ⟨(s.prod⁻¹).1 *ᵥ x, ?_, ?_⟩
    · rw [hpi]; exact word_prod_mem_sub L v hV hz' hinv hx
    · rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  · intro r' u' hu' he
    obtain ⟨s', -, rfl, hs'⟩ := hu'
    have hs'' : IsLowerUnipotentWord L v V (-h) r' s' := hs'
    have hw : s.prod⁻¹ * s'.prod = 1 := by
      have hmem : s.prod⁻¹ * s'.prod ∈ generatedGroup L K :=
        (generatedGroup L K).mul_mem ((generatedGroup L K).inv_mem (word_prod_mem_unipotent L v hSBound)) (word_prod_mem_unipotent L v hs'')
      have hm : PureShimura2.L.harm L (s.prod⁻¹ * s'.prod).1 := ((Submonoid.mem_units_iff _ _).1 (hGroupEstimate2 hmem).1).1
      refine eq_one_of_unipotent_fix L hz' hm ?_ ?_
      · rw [Matrix.mulVec_neg, Units.val_mul, ← mulVec_mulVec, ← he, mulVec_mulVec, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mulVec]
      · intro i x hx
        have h1 := word_prod_sub_mem_lo_pred L v hz' hs'' hx
        have h2 : (s.prod⁻¹).1 *ᵥ x - x ∈ lo L (-h) (i - 1) := by rw [hpi]; exact word_prod_sub_mem_lo_pred L v hz' hinv hx
        have h3 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1) := by
          have h4 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) - (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1 - 1) := by
            rw [hpi]; exact word_prod_sub_mem_lo_pred L v hz' hinv h1
          have := (lo L (-h) (i - 1)).add_mem h1 (lo_mono L (-h) (by omega) h4)
          simpa using this
        have e : (s.prod⁻¹ * s'.prod).1 *ᵥ x - x = (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) + ((s.prod⁻¹).1 *ᵥ x - x) := by
          rw [Units.val_mul, ← mulVec_mulVec, mulVec_sub]; abel
        rw [e]
        exact (lo L (-h) (i - 1)).add_mem h3 h2
    exact (inv_mul_eq_one.1 hw)

theorem unipotent_word_reach : UnipotentWordTranslation := unipotent_word_reach_of_estimates good_reduction_bound_holds2 unipotent_exponential_bounds

end PureShimura2.PadicLevelBounds
