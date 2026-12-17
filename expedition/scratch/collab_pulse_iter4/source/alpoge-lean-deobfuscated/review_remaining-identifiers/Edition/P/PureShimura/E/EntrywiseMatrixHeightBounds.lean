/- Reading edition
Develops entrywise bounds |xᵢⱼ| ≤ Tᵏ for real matrices under sums, products and
determinants, relates them to trace bounds after conjugation, and builds bounded dual
lattice bases.
-/

import P.PureShimura.R.RationalToRealMatrixEmbedding

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.SubmoduleModel
open Matrix Finset Pointwise
variable {m a b : ℕ} {T : ℝ} {x y : M m ℝ}
def Control (T : ℝ) (k : ℕ) (x : M m ℝ) : Prop := ∀ i j, |x i j| ≤ T ^ k
section
variable (h : 2 ≤ T)
include h
theorem le_pow_self2 (n : ℕ) : n ≤ T ^ n := (by exact_mod_cast Nat.lt_two_pow_self.le : (n : ℝ) ≤ 2 ^ n).trans (pow_le_pow_left₀ two_pos.le h n)
theorem pow_le_pow_of_le6 (l : a ≤ b) : T ^ a ≤ T ^ b := pow_le_pow_right₀ (one_le_two.trans h) l
theorem abs_sum_le_pow {n : ℕ} {f : Fin n → ℝ} (k : ∀ i, |f i| ≤ T ^ a) : |∑ i, f i| ≤ T ^ (a + n) :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => k i).trans (by
    rw [card_fin, nsmul_eq_mul, pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_pow_self2 h n) (pow_nonneg (two_pos.le.trans h) _)))
theorem abs_mul_le_pow {u v : ℝ} (p : |u| ≤ T ^ a) (q : |v| ≤ T ^ b) : |u * v| ≤ T ^ (a + b) :=
  abs_mul u v ▸ pow_add T a b ▸ mul_le_mul p q (abs_nonneg _) (pow_nonneg (two_pos.le.trans h) _)
theorem Control.mul (p : Control T a x) (q : Control T b y) : Control T (a + b + m) (x * y) := fun i j => abs_sum_le_pow h fun k => abs_mul_le_pow h (p i k) (q k j)
theorem Control.mono (p : Control T a x) (l : a ≤ b) : Control T b x := fun i j => (p i j).trans (pow_le_pow_of_le6 h l)
theorem Control.sum2 {n : ℕ} {f : Fin n → M m ℝ} (p : ∀ i, Control T a (f i)) : Control T (a + n) (∑ i, f i) := fun i j =>
  Matrix.sum_apply i j univ f ▸ abs_sum_le_pow h fun k => p k i j
theorem Control.det (p : Control T a x) : |x.det| ≤ T ^ (m.factorial + a * m) := (det_le (abv := .abs) p).trans (by
  rw [Fintype.card_fin, nsmul_eq_mul, pow_add, pow_mul]
  exact mul_le_mul_of_nonneg_right (le_pow_self2 h _) (by positivity))
end
theorem trace_intCast2 (A : M m ℤ) : (graphPoint A).trace = (A.trace : ℤ) := by simp [graphPoint, trace]

structure LatticeExpression (𝒜 : Set (M m ℝ)) (Λ : Submodule ℤ (M m ℝ)) (π : M m ℝ → M m ℝ) (T : ℝ) (c : ℕ) {N : ℕ} (w w' : Fin N → M m ℝ) (Δ : ℤ) :
    Prop where
  le : N ≤ c ∧ Δ ≠ 0 ∧ |(Δ : ℝ)| ≤ T ^ c
  mem : ∀ i, w i ∈ Λ ∧ w' i ∈ Λ ∧ Control T c (π (w i)) ∧ Control T c (π (w' i)) ∧ (w i * w' i).trace = Δ
  eq : ∀ x ∈ 𝒜, Δ • x = ∑ i, (x * w' i).trace • w i ∧ Δ • x = ∑ i, (x * w i).trace • w' i
theorem exists_lattice_expression (m : ℕ) : ∃ c, ∀ (s : Set (M m ℝ)) (π : M m ℝ →ₐ[ℝ] M m ℝ) (T : ℝ), 2 ≤ T → 1 ∈ s → (∀ x, (π x).trace = x.trace) →
    (∀ x ∈ s, x ∈ graphPoint.range ∧ Control T 1 (π x)) → (∀ x ∈ Algebra.adjoin ℝ s, (∀ y ∈ Algebra.adjoin ℝ s, (x * y).trace = 0) → x = 0) →
    ∃ N w w' Δ, LatticeExpression (N := N) (Algebra.adjoin ℝ s) (Submodule.span ℤ s ^ (m * m + 1)) π T c w w' Δ := by
  obtain ⟨k, hk⟩ : ∃ k, k = (1 + m) * (m * m + 1) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = (m * m).factorial + (k + k + m + m) * (m * m) := ⟨_, rfl⟩
  refine ⟨l + k + m * m, fun s π T h o tr b nd => ?_⟩
  have hSpanMono : Monotone fun j => Submodule.span ℝ (s ^ j) := fun i j l => Submodule.span_mono (Set.pow_subset_pow_right o l)
  have fr : ∀ V : Submodule ℝ (M m ℝ), Module.finrank ℝ V ≤ m * m := fun V => V.finrank_le.trans_eq (by simp [Module.finrank_matrix])
  have wd : ∀ j, ∀ x ∈ s ^ j, x ∈ Algebra.adjoin ℝ s ∧ x ∈ graphPoint.range ∧ Control T ((1 + m) * j) (π x) := fun j => by
    induction j with
    | zero =>
      rintro _ rfl
      exact ⟨one_mem _, one_mem _, fun i j => by rw [map_one, one_apply]; split_ifs <;> simp⟩
    | succ j ih =>
      rintro _ ⟨x, u, y, v, rfl⟩
      exact ⟨mul_mem (ih x u).1 (Algebra.subset_adjoin v), mul_mem (ih x u).2.1 (b y v).1,
        map_mul π x y ▸ ((ih x u).2.2.mul h (b y v).2).mono h (by grind)⟩
  have top : ∀ x ∈ Algebra.adjoin ℝ s, x ∈ Submodule.span ℝ (s ^ (m * m + 1)) := by
    obtain ⟨j, l, e⟩ : ∃ j < m * m + 1, Submodule.span ℝ (s ^ j) = Submodule.span ℝ (s ^ (j + 1)) := by
      by_contra! n
      have : ∀ j ≤ m * m + 1, j ≤ Module.finrank ℝ (Submodule.span ℝ (s ^ j)) := fun j => j.rec (fun _ => Nat.zero_le _)
        fun j ih l => (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt ((hSpanMono j.le_succ).lt_of_ne (n j l)))
      exact absurd ((this _ le_rfl).trans (fr _)) (by omega)
    refine fun x u => hSpanMono l.le ((Algebra.adjoin_eq_span ℝ s).le.trans (Submodule.span_le.2 fun x u => ?_) u)
    induction u using Submonoid.closure_induction_right with
    | one => exact hSpanMono j.zero_le (Submodule.subset_span rfl)
    | mul_right x _ y v ih =>
      refine e.ge ?_
      rw [pow_succ, ← Submodule.span_mul_span]
      exact Submodule.mul_mem_mul ih (Submodule.subset_span v)
  obtain ⟨w, hSpanMem, hSpanEq, hFinrankEq⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (s ^ (m * m + 1))
  have hSpanFinite := fr (Submodule.span ℝ (s ^ (m * m + 1)))
  rw [← hSpanEq] at top
  clear hSpanEq
  generalize Module.finrank ℝ (Submodule.span ℝ (s ^ (m * m + 1))) = N at w hSpanMem hFinrankEq hSpanFinite top
  choose W hW using fun i => (wd _ _ (hSpanMem i)).2.1
  obtain ⟨G, hG⟩ : ∃ G : M N ℤ, ∀ i j, (w i * w j).trace = graphPoint G i j :=
    ⟨of fun i j => (W i * W j).trace, fun i j => by rw [← hW, ← hW, ← map_mul, trace_intCast2]; rfl⟩
  have hGramSymm : (graphPoint G)ᵀ = graphPoint G := Matrix.ext fun i j => by rw [transpose_apply, ← hG, ← hG, trace_mul_comm]
  have hLinearApproach : ∀ i, Control T k (π (w i)) := fun i => hk ▸ (wd _ _ (hSpanMem i)).2.2
  have hGramApproach : Control T (k + k + m + m) (graphPoint G) := fun i j => by
    rw [← hG, ← tr, map_mul]
    exact abs_sum_le_pow h fun p => (hLinearApproach i).mul h (hLinearApproach j) p p
  have hDetBound : ∀ x : M N ℝ, Control T (k + k + m + m) x → |x.det| ≤ T ^ l := fun x u =>
    (u.det h).trans (pow_le_pow_of_le6 h (hl ▸ add_le_add (Nat.factorial_le hSpanFinite) (Nat.mul_le_mul_left _ hSpanFinite)))
  have d : (G.det : ℝ) = (graphPoint G).det := (Int.castRingHom ℝ).map_det G
  have ad : ∀ i j, (G.adjugate i j : ℝ) = (graphPoint G).adjugate i j := congrFun₂ ((Int.castRingHom ℝ).map_adjugate G)
  have t1 : ∀ (c : Fin N → ℝ) j, ((∑ i, c i • w i) * w j).trace = (c ᵥ* graphPoint G) j := fun c j => by
    simp [sum_mul, hG, vecMul, dotProduct]
  have t2 : ∀ (x : M m ℝ) i, (x * ∑ j, G.adjugate i j • w j).trace = ((graphPoint G).adjugate *ᵥ fun j => (x * w j).trace) i := fun x i => by
    simp only [mul_sum, mul_smul_comm, trace_sum, trace_smul, zsmul_eq_mul (_ : ℝ), ad]
    rfl
  have hIntSpanMem : ∀ i, w i ∈ Submodule.span ℤ s ^ (m * m + 1) := fun i => Submodule.span_pow (R := ℤ) s _ ▸ Submodule.subset_span (hSpanMem i)
  refine ⟨N, w, fun i => ∑ j, G.adjugate i j • w j, G.det, ⟨by omega, fun z => ?_, d ▸ (hDetBound _ hGramApproach).trans (pow_le_pow_of_le6 h (by omega))⟩,
    fun i => ⟨hIntSpanMem i, sum_mem fun j _ => Submodule.smul_mem _ _ (hIntSpanMem j), (hLinearApproach i).mono h (by omega), ?_, ?_⟩, fun x u => ?_⟩
  · obtain ⟨c, c0, e⟩ := exists_vecMul_eq_zero_iff.2 (d.symm.trans (Int.cast_eq_zero.2 z))
    refine c0 (funext (Fintype.linearIndependent_iff.1 hFinrankEq c (nd _ (sum_mem fun i _ => Subalgebra.smul_mem _ (wd _ _ (hSpanMem i)).1 _)
      fun y u => ?_)))
    obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (top y u)
    simp [mul_sum, t1, e]
  · rw [map_sum]
    refine (Control.sum2 (a := l + k) h fun j p q => ?_).mono h (by omega)
    rw [map_zsmul, Matrix.smul_apply, zsmul_eq_mul, ad, adjugate_apply]
    refine abs_mul_le_pow h (hDetBound _ fun u v => ?_) (hLinearApproach j p q)
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [abs_one.trans_le (one_le_pow₀ (one_le_two.trans h)), abs_zero.trans_le (by positivity), hGramApproach u v]
  · simp only [t2, hG, d]
    exact (congrFun₂ ((congrArg _ hGramSymm).trans (adjugate_mul _)) i i).trans (by simp)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (top x u)
  simp only [t2, t1]
  simp only [← Int.cast_smul_eq_zsmul ℝ, d, ad, smul_sum, smul_smul]
  refine ⟨sum_congr rfl fun i _ => ?_, Eq.trans (sum_congr rfl fun i _ => ?_) sum_comm⟩
  · rw [show (fun j => (c ᵥ* graphPoint G) j) = graphPoint G *ᵥ c by rw [← vecMul_transpose, hGramSymm], mulVec_mulVec, adjugate_mul]
    simp [smul_mulVec]
  · rw [← sum_smul]
    exact congrArg (· • w i) ((congrFun (vecMul_vecMul c (graphPoint G) (graphPoint G).adjugate) i).trans (by simp [mul_adjugate, vecMul_smul])).symm

def powAct {G G' : M m ℝ} (h : G' * G = 1) : M m ℝ →ₐ[ℝ] M m ℝ :=
  .ofLinearMap (LinearMap.mulRight ℝ G' ∘ₗ LinearMap.mulLeft ℝ G) ((congrArg (· * G') (mul_one G)).trans (mul_eq_one_comm.1 h))
    fun x y => by simp [mul_assoc, ← mul_assoc G' G, h]
theorem scale2 {s : Set (M m ℝ)} (f : M m ℝ →ₐ[ℝ] M m ℝ) (q r : ℕ) (h : ∀ x ∈ s, ∃ y ∈ Submodule.span ℤ s, q • f x = x + r • y) {j : ℕ}
    (cartanForm_map_one : q = 1 ∨ r = 1) (u : x ∈ Submodule.span ℤ s ^ j) : ∃ y ∈ Submodule.span ℤ s ^ j, q ^ j • f x = x + r • y := by
  induction u using Submodule.pow_induction_on_left' with
  | algebraMap t => exact ⟨0, zero_mem _, by simp⟩
  | add x y i _ _ a b =>
    obtain ⟨⟨u, a, a'⟩, v, b, b'⟩ := And.intro a b
    exact ⟨u + v, add_mem a b, by rw [map_add, smul_add, a', b']; module⟩
  | mem_mul x a i y b c =>
    obtain ⟨u, a1, a'⟩ : ∃ y ∈ Submodule.span ℤ s, q • f x = x + r • y := Submodule.span_induction h ⟨0, zero_mem _, by simp⟩
      (fun x y _ _ ⟨u, a, a'⟩ ⟨v, b, b'⟩ => ⟨u + v, add_mem a b, by rw [map_add, smul_add, a', b']; module⟩)
      (fun t x _ ⟨u, a, a'⟩ => ⟨t • u, Submodule.smul_mem _ _ a, by rw [map_zsmul, smul_comm, a']; module⟩) a
    obtain ⟨v, c, c'⟩ := c
    refine ⟨x * v + u * y + r • (u * v), ?_, ?_⟩
    · rw [pow_succ']
      exact add_mem (add_mem (Submodule.mul_mem_mul a c) (Submodule.mul_mem_mul a1 b)) (nsmul_mem (Submodule.mul_mem_mul a1 c) _)
    · rw [map_mul, pow_succ', ← smul_mul_smul_comm, a', c']
      simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
      module
theorem mem_subring_of_mem_span_pow {s : Set (M m ℝ)} {R : Subring (M m ℝ)} (h : s ⊆ R) {j : ℕ} (u : x ∈ Submodule.span ℤ s ^ j) : x ∈ R :=
  Submodule.pow_induction_on_left _ (C := (· ∈ R)) (intCast_mem R) (fun _ _ => add_mem)
    (fun _ a _ => mul_mem (Submodule.span_le (p := R.toAddSubgroup.toIntSubmodule).2 h a)) u
theorem hTransfer5 {P P' : M m ℝ} (i : P * P' = 1) (h : xᵀ * (Pᵀ * P) = Pᵀ * P * y) : (y * x).trace = ∑ j, ∑ i, (P * x * P') i j ^ 2 := by
  have : (P * x * P')ᵀ * (P * x * P') = P * (y * x) * P' := by
    have := congrArg (P'ᵀ * · * x * P') h
    simpa only [transpose_mul, ← mul_assoc, ← transpose_mul P P', i, transpose_one, one_mul] using this
  rw [← one_mul (y * x), ← mul_eq_one_comm.1 i, ← trace_mul_cycle, ← this]
  simp only [trace, Matrix.diag, mul_apply (M := _ᵀ), transpose_apply, sq]
theorem linear_approach_of_trace_bound {P P' : M m ℝ} (i : P * P' = 1) (h : xᵀ * (Pᵀ * P) = Pᵀ * P * y) (ten_pow_eight_le_T : 0 ≤ T) (l : (y * x).trace ≤ T ^ 2) :
    Control T 1 (P * x * P') := fun p q => (abs_le_of_sq_le_sq (((single_le_sum (f := fun p => (P * x * P') p q ^ 2)
  (fun _ _ => sq_nonneg _) (mem_univ p)).trans (single_le_sum (f := fun q => ∑ p, (P * x * P') p q ^ 2)
    (fun _ _ => by positivity) (mem_univ q))).trans (hTransfer5 i h ▸ l)) ten_pow_eight_le_T).trans_eq (pow_one T).symm
theorem trace_bound_of_linear_approach {P P' : M m ℝ} (i : P * P' = 1) (h : xᵀ * (Pᵀ * P) = Pᵀ * P * y) (ten_pow_eight_le_T : 2 ≤ T) (l : Control T a (P * x * P')) :
    (y * x).trace ≤ T ^ (a + a + m + m) :=
  hTransfer5 i h ▸ le_of_abs_le (abs_sum_le_pow ten_pow_eight_le_T fun q => abs_sum_le_pow ten_pow_eight_le_T fun p => sq ((P * x * P') p q) ▸ abs_mul_le_pow ten_pow_eight_le_T (l p q) (l p q))
open scoped MatrixOrder in
theorem posDef_eq_transpose_mul_self {Q : M m ℝ} (h : Q.PosDef) : ∃ P P' : M m ℝ, P * P' = 1 ∧ Q = Pᵀ * P :=
  let ⟨P, ⟨u, a⟩, b⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.isStrictlyPositive
  ⟨P, ↑u⁻¹, a ▸ u.mul_inv, b⟩

theorem mem_span_words {α P P' G G' : M m ℝ} {Λ : Submodule ℤ (M m ℝ)} {c N : ℕ} {w w' : Fin N → M m ℝ} {Δ : ℤ} (h : 2 ≤ T) (m0 : 0 < m)
    (d : LatticeExpression {x | Commute x α} Λ (P * · * P') T c w w' Δ) (i : P * P' = 1) (j : G * G' = 1) (g : Commute G α) (dg : |G'.det| = 1)
    (int : ∀ x ∈ Λ, Commute x α ∧ x ∈ graphPoint.range ∧ G * x * G' ∈ graphPoint.range)
    (fl : ∀ z ∈ graphPoint.range, (∀ x, Commute x α → Commute x z) → z ≠ 0 → IsUnit z)
    (hNondegenerate17 : ∀ u v : Fin m → ℤ, (∀ x, Commute x α → (fun i => (u i : ℝ)) ⬝ᵥ x *ᵥ (fun i => (v i : ℝ)) = 0) → u = 0 ∨ v = 0) :
    ∃ κ, G * κ ∈ graphPoint.range ∧ κ ≠ 0 ∧ (∀ x, Commute x α → Commute x κ) ∧ Control T (4 * c + 3 * m) (P * κ * P') := by
  have hDiscNe : (Δ : ℝ) ≠ 0 := Int.cast_ne_zero.2 d.le.2.1
  have isFormula_cases : ∀ u u' : Fin N → M m ℝ, (∀ i, u i ∈ Λ ∧ u' i ∈ Λ) → (∀ x, Commute x α → Δ • x = ∑ i, (x * u' i).trace • u i ∧
      Δ • x = ∑ i, (x * u i).trace • u' i) → ∀ y x, Commute x α → Commute x (∑ i, u i * y * u' i) := fun u u' k e y x v =>
    smul_right_injective _ hDiscNe (by
      simp only [Int.cast_smul_eq_zsmul, mul_sum, sum_mul, smul_sum]
      refine (sum_congr rfl fun i _ => ?_).trans ((sum_comm (f := fun i j => (x * u i * u' j).trace • (u j * y * u' i))).trans
        (sum_congr rfl fun j _ => ?_))
      · rw [← mul_assoc, ← mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, (e _ (v.mul_left (int _ (k i).1).1)).1]
        simp only [sum_mul, smul_mul_assoc]
      · rw [mul_assoc, ← mul_smul_comm, (e _ ((int _ (k j).2).1.mul_left v)).2]
        simp only [mul_sum, mul_smul_comm, trace_mul_cycle x])
  have P0 : P.det ≠ 0 := (isUnit_det_of_right_inverse i).ne_zero
  obtain ⟨t, t0, e⟩ : ∃ t : ℝ, 0 < t ∧ t ^ m = |P.det| := ⟨_, Real.rpow_pos_of_pos (abs_pos.2 P0) _,
    Real.rpow_inv_natCast_pow (abs_nonneg _) m0.ne'⟩
  obtain ⟨v, v0, v1⟩ := finite_order_congruent_four_eq_id (P := P * G') m0 (by rwa [← abs_ne_zero, det_mul, abs_mul, dg, mul_one, abs_ne_zero]) t0
    (by rw [det_mul, abs_mul, dg, mul_one, e])
  obtain ⟨u, u0, u1⟩ := finite_order_congruent_four_eq_id (P := P'ᵀ) m0 (det_transpose P' ▸ (isUnit_det_of_left_inverse i).ne_zero) (inv_pos.2 t0) (by
    rw [inv_pow, e, det_transpose, ← abs_inv, eq_inv_of_mul_eq_one_right ((det_mul P P').symm.trans (i ▸ det_one))])
  have hCastOuter : graphPoint (vecMulVec v u) = vecMulVec (fun i => (v i : ℝ)) fun i => (u i : ℝ) := Matrix.ext fun _ _ => Int.cast_mul _ _
  have hConjApproach : Control T 0 (P * (G' * graphPoint (vecMulVec v u)) * P') := fun p q => by
    rw [← mul_assoc P, hCastOuter, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, vecMulVec_apply, abs_mul, pow_zero, ← mul_inv_cancel₀ t0.ne']
    exact mul_le_mul (v1 p) (u1 q) (abs_nonneg _) t0.le
  have pm : ∀ x y, P * (x * y) * P' = P * x * P' * (P * y * P') := fun x y => by
    simp only [mul_assoc, ← mul_assoc P' P, mul_eq_one_comm.1 i, one_mul]
  by_contra! n
  replace n := fun k => by_contra fun z => n (∑ i, w i * (G' * graphPoint (vecMulVec v u) * w k) * w' i) (by
    simp only [mul_sum, ← mul_assoc]
    exact sum_mem fun i _ => mul_mem (mul_mem (mul_mem (int _ (d.mem i).1).2.2 ⟨_, rfl⟩) (int _ (d.mem k).1).2.1)
      (int _ (d.mem i).2.1).2.1) z (isFormula_cases w w' (fun i => ⟨(d.mem i).1, (d.mem i).2.1⟩) d.eq _) (by
    rw [mul_sum, sum_mul]
    refine (Control.sum2 h fun i => ?_).mono h (add_le_add (by omega : c + (0 + c + m) + m + c + m ≤ 3 * c + 3 * m) d.le.1) |>.mono h (by omega)
    rw [pm, pm, pm]
    exact ((d.mem i).2.2.1.mul h (hConjApproach.mul h (d.mem k).2.2.1)).mul h (d.mem i).2.2.2.1)
  have hSolution := isFormula_cases w' w (fun i => ⟨(d.mem i).2.1, (d.mem i).1⟩) (fun x k => (d.eq x k).symm) 1
  simp only [mul_one] at hSolution
  obtain ⟨ζ, hZetaSpec⟩ := fl _ (sum_mem fun i _ => mul_mem (int _ (d.mem i).2.1).2.1 (int _ (d.mem i).1).2.1) hSolution fun z => by
    have := congrArg trace z
    simp only [trace_sum, trace_mul_comm (w' _), (d.mem _).2.2.2.2, sum_const, card_fin, trace_zero, nsmul_eq_mul, mul_eq_zero, hDiscNe,
      or_false, Nat.cast_eq_zero] at this
    subst this
    simpa [hDiscNe] using congrFun₂ (d.eq 1 (Commute.one_left α)).1 ⟨0, m0⟩ ⟨0, m0⟩
  refine (hNondegenerate17 u v fun x k => mul_left_cancel₀ hDiscNe ?_).elim u0 v0
  have t1 : ∀ k, (w k * (ζ * (G' * graphPoint (vecMulVec v u)))).trace = 0 := fun k => by
    rw [trace_mul_comm, mul_assoc, hZetaSpec, sum_mul, trace_sum, ← trace_zero (Fin m) ℝ, ← n k, trace_sum]
    exact sum_congr rfl fun i _ => (trace_mul_cycle _ _ _).symm
  have := congrArg (fun y => (y * (ζ * (G' * graphPoint (vecMulVec v u)))).trace) (d.eq (x * G * ↑ζ⁻¹) ((k.mul_left g).mul_left
    (Commute.units_inv_left (hZetaSpec ▸ (hSolution α (.refl α)).symm)))).1
  simp only [sum_mul, smul_mul_assoc, trace_sum, trace_smul, t1, smul_zero, sum_const_zero] at this
  rwa [mul_assoc, Units.inv_mul_cancel_left, mul_assoc, ← mul_assoc G, j, one_mul, hCastOuter, mul_vecMulVec, trace_vecMulVec,
    dotProduct_comm, zsmul_eq_mul, ← mul_zero (Δ : ℝ)] at this

end PureShimura2.ModularFunctionBounds.SubmoduleModel
