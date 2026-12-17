/- Reading edition
Proves p-adic entrywise bounds for powers and adjoints of matrices near the identity,
fixed-vector consequences, and compatibility lemmas for rational casts, spans and adelic
limit matrices.
-/

import P.PureShimura.U.UltrametricMatrixEntryBounds
import P.PureShimura.G.GaloisStepPreservationProof
import P.PureShimura.A.AlgebraicGroupStructuralInputs

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2 PureShimura2.L
section
variable {n l : ℕ} [hl : Fact l.Prime] {γ : SquareMatrix n ℚ_[l]}
theorem entrywiseBounded_one_matrix : centralizerAlgebra 1 (1 : SquareMatrix n ℚ_[l]) := fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp
theorem centralizerAlgebra.add {r : ℝ} {A B : SquareMatrix n ℚ_[l]} (h : centralizerAlgebra r A) (h' : centralizerAlgebra r B) : centralizerAlgebra r (A + B) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem centralizerAlgebra.int {r : ℝ} (h : centralizerAlgebra r (γ - 1)) (r1 : r ≤ 1) : centralizerAlgebra 1 γ := sub_add_cancel γ 1 ▸ centralizerAlgebra.add (fun i j => (h i j).trans r1) entrywiseBounded_one_matrix
theorem centralizerAlgebra.pow_sub_one_bounded {r : ℝ} (h : centralizerAlgebra r (γ - 1)) (hrZeroCond : 0 ≤ r) (r1 : r ≤ 1) (k : ℕ) : centralizerAlgebra r (γ ^ k - 1) := by
  induction k with
  | zero => exact fun i j => by simpa using hrZeroCond
  | succ k ih =>
    rw [show γ ^ (k + 1) - 1 = γ * (γ ^ k - 1) + (γ - 1) by rw [pow_succ']; noncomm_ring]
    exact (one_mul r ▸ (h.int r1).mul ih one_pos.le hrZeroCond).add h
theorem interp {r : ℝ} (h : centralizerAlgebra r (γ - 1)) (hrZeroCond : 0 ≤ r) (r1 : r ≤ 1) (m : ℕ) : centralizerAlgebra (r * r) (γ ^ m - 1 - (m : ℚ_[l]) • (γ - 1)) ∧
    centralizerAlgebra (r * r) (∑ i ∈ Finset.range m, γ ^ i - (m : ℚ_[l]) • 1 - (m.choose 2 : ℚ_[l]) • (γ - 1)) := by
  induction m with
  | zero => exact ⟨fun i j => by simpa using mul_nonneg hrZeroCond hrZeroCond, fun i j => by simpa using mul_nonneg hrZeroCond hrZeroCond⟩
  | succ m ih =>
    constructor
    · rw [show γ ^ (m + 1) - 1 - ((m + 1 : ℕ) : ℚ_[l]) • (γ - 1) = (γ ^ m - 1 - (m : ℚ_[l]) • (γ - 1)) + (γ ^ m - 1) * (γ - 1) by
        rw [pow_succ, Nat.cast_succ, add_smul, one_smul, sub_mul, mul_sub, mul_one, one_mul]; abel]
      exact ih.1.add ((h.pow_sub_one_bounded hrZeroCond r1 m).mul h hrZeroCond hrZeroCond)
    · convert ih.2.add ih.1 using 1
      rw [Finset.sum_range_succ, Nat.choose_succ_succ' m 1, Nat.choose_one_right, Nat.cast_succ, Nat.cast_add, add_smul, add_smul,
        one_smul]
      abel
theorem eq_zero_of_geom_sum_kernel (h2 : 2 < l) (h : centralizerAlgebra ‖(l : ℚ_[l])‖ (γ - 1)) {m : ℕ} (hm : m.Prime) {v : Vec2 n ℚ_[l]}
    (e : (∑ i ∈ Finset.range m, γ ^ i) *ᵥ v = 0) : v = 0 := by
  have r1 : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
  have m0 : 0 < ‖(m : ℚ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hm.ne_zero)
  obtain ⟨a, b⟩ : ‖(l : ℚ_[l])‖ ≤ ‖(m : ℚ_[l])‖ ∧ ‖(m.choose 2 : ℚ_[l])‖ ≤ ‖(m : ℚ_[l])‖ := by
    by_cases c : m = l
    · subst c
      obtain ⟨k, hk⟩ := hm.dvd_choose_self two_ne_zero h2
      rw [hk, Nat.cast_mul, norm_mul]
      exact ⟨le_rfl, mul_le_of_le_one_right m0.le (IsUltrametricDist.norm_natCast_le_one _ k)⟩
    · rw [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hl.out hm).2 (Ne.symm c))]
      exact ⟨r1.le, IsUltrametricDist.norm_natCast_le_one _ _⟩
  have := (centralizerAlgebra.add (r := ‖(m : ℚ_[l])‖ * ‖(l : ℚ_[l])‖) (fun i j => ((interp h (norm_nonneg _) r1.le m).2 i j).trans
    (mul_le_mul_of_nonneg_right a (norm_nonneg _))) fun i j => (h.smul (m.choose 2 : ℚ_[l]) i j).trans
      (mul_le_mul_of_nonneg_right b (norm_nonneg _))).mul_vec_eq_of_cm_fixed_torsion (by positivity) v
  rw [sub_add_cancel, sub_mulVec, e, zero_sub, norm_neg, smul_mulVec, one_mulVec, norm_smul, mul_assoc,
    mul_le_mul_iff_right₀ m0] at this
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])
theorem fixed_of_pow_fixed (h2 : 2 < l) {m : ℕ} (h0 : 0 < m) : ∀ {γ : SquareMatrix n ℚ_[l]}, centralizerAlgebra ‖(l : ℚ_[l])‖ (γ - 1) → ∀ {v}, γ ^ m *ᵥ v = v → γ *ᵥ v = v := by
  induction m using induction_on_primes with
  | zero => omega
  | one => exact fun _ _ e => by rwa [pow_one] at e
  | prime_mul q m hq ih =>
    refine fun {γ} h v e => ih (Nat.pos_of_mul_pos_left h0) h (sub_eq_zero.1 (eq_zero_of_geom_sum_kernel h2
      (h.pow_sub_one_bounded (norm_nonneg _) Padic.norm_p_lt_one.le m) hq ?_))
    rw [show γ ^ m *ᵥ v - v = (γ ^ m - 1) *ᵥ v by rw [sub_mulVec, one_mulVec], mulVec_mulVec, geom_sum_mul, ← pow_mul, mul_comm m,
      sub_mulVec, e, one_mulVec, sub_self]
theorem auxiliary_bound_of_function_estimate (U : RationalSubspace n) {a : Vec2 n ℚ_[l]} (h : a ∈ baseChangeSpan ℚ_[l] U) : ∃ N : ℕ, 0 < N ∧ ∀ ε > 0, ∃ b : Vec2 n ℤ, matrixCentralizer b ∈ U ∧
    ‖(N : ℚ_[l]) • a - ratVecCast ℚ_[l] (matrixCentralizer b)‖ ≤ ε := by
  have hCentralizerSmul : ∀ (k : ℤ) (b : Vec2 n ℤ), matrixCentralizer (k • b) = (k : ℚ) • matrixCentralizer b ∧ ratVecCast ℚ_[l] (matrixCentralizer (k • b)) = (k : ℚ_[l]) • ratVecCast ℚ_[l] (matrixCentralizer b) := fun k b =>
    ⟨funext fun i => by simp [matrixCentralizer], funext fun i => by simp [matrixCentralizer, ratVecCast]⟩
  have n1 : ∀ (c : ℚ_[l]) (v : Vec2 n ℚ_[l]) ε, ‖c‖ ≤ 1 → ‖v‖ ≤ ε → ‖c • v‖ ≤ ε := fun c v ε a b =>
    (norm_smul c v).trans_le ((mul_le_of_le_one_left (norm_nonneg _) a).trans b)
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨d, A, -, d0, e, -⟩ := LinearGroup.exists_common_denominator_vec x x
    refine ⟨d, d0, fun ε h => ⟨A, e ▸ U.smul_mem _ hx, (norm_eq_zero.2 (sub_eq_zero.2 (funext fun i => ?_))).trans_le h.le⟩⟩
    simp [e, ratVecCast]
  | zero => exact ⟨1, one_pos, fun ε h => ⟨0, LinearGroup.cast_zero4 ▸ U.zero_mem, (norm_eq_zero.2 (funext fun i => by simp [ratVecCast, matrixCentralizer])).trans_le h.le⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, a, b⟩ := hx
    obtain ⟨N', a', b'⟩ := hy
    refine ⟨N * N', Nat.mul_pos a a', fun ε h => ?_⟩
    obtain ⟨z, c, d⟩ := b ε h
    obtain ⟨z', c', d'⟩ := b' ε h
    refine ⟨(N' : ℤ) • z + (N : ℤ) • z', ?_, le_of_eq_of_le (congrArg norm (funext fun i => ?_))
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (n1 N' _ ε (IsUltrametricDist.norm_natCast_le_one _ _) d)
        (n1 N _ ε (IsUltrametricDist.norm_natCast_le_one _ _) d')))⟩
    · convert U.add_mem (U.smul_mem N' c) (U.smul_mem N c') using 1
      exact funext fun i => by simp [matrixCentralizer]
    · simp [matrixCentralizer, ratVecCast]
      ring
  | smul c x _ hx =>
    obtain ⟨N, a, b⟩ := hx
    obtain ⟨m, hm⟩ := small l ‖c‖
    rw [← norm_mul] at hm
    refine ⟨l ^ m * N, Nat.mul_pos (pow_pos hl.out.pos m) a, fun ε h => ?_⟩
    obtain ⟨z, c', d⟩ := b ε h
    obtain ⟨k, hk⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨_, hm⟩ : ℤ_[l]) h
    refine ⟨k • z, (hCentralizerSmul k z).1 ▸ U.smul_mem _ c', le_of_eq_of_le (congrArg norm ?_) ((IsUltrametricDist.norm_add_le_max _
      ((((l ^ m : ℕ) : ℚ_[l]) * c - k) • ratVecCast ℚ_[l] (matrixCentralizer z))).trans (max_le (n1 _ _ ε hm d) ((norm_smul _ _).trans_le
        ((mul_le_of_le_one_right (norm_nonneg _) ((pi_norm_le_iff_of_nonneg one_pos.le).2 fun i => ?_)).trans
          ((dist_eq_norm _ _).symm.trans_le hk.le)))))⟩
    · rw [(hCentralizerSmul k z).2, Nat.cast_mul]
      module
    · simpa [ratVecCast, matrixCentralizer] using IsUltrametricDist.norm_intCast_le_one ℚ_[l] (z i)
theorem card_le_iff_exists {b : Vec2 n ℤ} {j : ℕ} : (∀ i, (l : ℤ) ^ j ∣ b i) ↔ ‖ratVecCast ℚ_[l] (matrixCentralizer b)‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by
  rw [pi_norm_le_iff_of_nonneg (by positivity), Padic.norm_p, inv_pow, ← _root_.zpow_natCast, ← _root_.zpow_neg]
  exact forall_congr' fun i => by simpa [ratVecCast, matrixCentralizer] using (Padic.norm_int_le_pow_iff_dvd (b i) j).symm
theorem eq_zero_of_norm_le_mul_pow {v : Vec2 n ℚ_[l]} {r : ℝ} (h : ∀ j : ℕ, ‖v‖ ≤ r * ‖(l : ℚ_[l])‖ ^ j) : v = 0 := norm_le_zero_iff.1
  (ge_of_tendsto' (mul_zero r ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one).const_mul r) h)
theorem entrywiseBounded_ad (Lt : LieLattice2 n) (x : Vec2 n ℚ_[l]) : centralizerAlgebra ‖x‖ (ad Lt _ x) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => (norm_mul _ _).trans_le
    ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (norm_le_pi_norm x k))
end
section
variable {n : ℕ} {F : Type} [Field F] [CharZero F] {Lt : LieLattice2 n}
theorem map_sub_one2 {R S : Type} [Ring R] [Ring S] (f : R →+* S) (x : R) : f x - 1 = f (x - 1) := by rw [map_sub, map_one]
theorem ratCast_mulVec2 (α : SquareMatrix n ℚ) (x : Vec2 n ℚ) : α.map Rat.cast *ᵥ ratVecCast F x = ratVecCast F (α *ᵥ x) :=
  funext fun i => (RingHom.map_mulVec (Rat.castHom F) α x i).symm
theorem ad_ratCast2 (t : Vec2 n ℚ) : ad Lt F (ratVecCast F t) = (ad Lt ℚ t).map Rat.cast := Matrix.ext fun i j => by
  simp [ad, ratVecCast, Matrix.sum_apply]
theorem ratCast_injective {x y : Vec2 n ℚ} (h : ratVecCast F x = ratVecCast F y) : x = y := funext fun i => Rat.cast_injective (congrFun h i)
theorem ratCast_zero : ratVecCast F (0 : Vec2 n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem ratCast_mem_ambientCone {U : RationalSubspace n} {x : Vec2 n ℚ} (h : x ∈ U) : ratVecCast F x ∈ baseChangeSpan F U := Submodule.subset_span ⟨x, h, rfl⟩
theorem comp_mulVec3 (φ : F →ₗ[ℚ] ℚ) (α : SquareMatrix n ℚ) (y : Vec2 n F) : α *ᵥ (φ ∘ y) = φ ∘ (α.map Rat.cast *ᵥ y) := funext fun i => by
  simp [mulVec, dotProduct, ← Rat.smul_def]
theorem mulVec_mem_of_span {U : RationalSubspace n} {W : Submodule F (Vec2 n F)} (A : SquareMatrix n F) (h : ∀ x ∈ U, A *ᵥ ratVecCast F x ∈ W) : ∀ x ∈ baseChangeSpan F U, A *ᵥ x ∈ W :=
  (Submodule.span_le (p := W.comap A.mulVecLin)).2 (by rintro _ ⟨x, a, rfl⟩; exact h x a)
theorem kernel_inclusion_ratCast {α β : SquareMatrix n ℚ} (h : ∀ x, α *ᵥ x = 0 → β *ᵥ x = 0) {y : Vec2 n F} (e : α.map Rat.cast *ᵥ y = 0) :
    β.map Rat.cast *ᵥ y = 0 := mulVec_mem_of_span (W := ⊥) (U := LinearMap.ker α.mulVecLin) _
  (fun x a => show _ = 0 by rw [ratCast_mulVec2, h x a, ratCast_zero]) y (mem_span_iff_functionals.2 fun φ => show α *ᵥ _ = 0 by
    rw [comp_mulVec3, e]; exact funext fun _ => map_zero φ)
omit [CharZero F] in
theorem invariant_of_adjoin {A B : SquareMatrix n F} {W : Submodule F (Vec2 n F)} (h : ∀ x ∈ W, A *ᵥ x ∈ W) (b : B ∈ Algebra.adjoin F {A}) :
    ∀ x ∈ W, B *ᵥ x ∈ W := by
  induction b using Algebra.adjoin_induction with
  | mem z hz => exact Set.mem_singleton_iff.1 hz ▸ h
  | algebraMap r => exact fun x a => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact W.smul_mem r a
  | add x y _ _ hx hy => exact fun z a => add_mulVec x y z ▸ W.add_mem (hx z a) (hy z a)
  | mul x y _ _ hx hy => exact fun z a => mulVec_mulVec z x y ▸ hx _ (hy z a)
omit [CharZero F] in
theorem pow_mulVec_fixed {A : SquareMatrix n F} {v : Vec2 n F} (h : A *ᵥ v = v) (k : ℕ) : A ^ k *ᵥ v = v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, ih]
omit [CharZero F] in
theorem exists_shift_fixed_of_commute {A B : SquareMatrix n F} (c : Commute A B) (h1 : ∀ k, 0 < k → ∀ v, B ^ k *ᵥ v = v → (B - 1) *ᵥ v = 0)
    (h2 : ∀ v, (B - 1) *ᵥ (B - 1) *ᵥ v = 0 → (B - 1) *ᵥ v = 0) :
    ∃ i ≤ n, ∀ k, 0 < k → ∀ v, (A * B ^ i) ^ k *ᵥ v = v → B *ᵥ v = v := by
  by_contra! h
  choose! k hK6 v v1 v2 using h
  obtain ⟨K, K0, hK⟩ : ∃ K, 0 < K ∧ ∀ i ≤ n, k i ∣ K := ⟨∏ i ∈ Finset.range (n + 1), k i,
    Finset.prod_pos fun i a => hK6 i (Finset.mem_range_succ_iff.1 a), fun i a => Finset.dvd_prod_of_mem _ (Finset.mem_range_succ_iff.2 a)⟩
  let T := fun i => (A * B ^ i) ^ K
  have c1 : ∀ i, Commute B (T i) := fun i => (c.symm.mul_right ((Commute.refl B).pow_right i)).pow_right K
  have c2 : ∀ i j, Commute (T i) (T j) := fun i j => ((((Commute.refl A).mul_right (c.pow_right j)).pow_right K).mul_left
    ((c1 j).pow_left i)).pow_left K
  have hCommMulVec : ∀ {X Y : SquareMatrix n F}, Commute X Y → ∀ v, X *ᵥ Y *ᵥ v = Y *ᵥ X *ᵥ v := fun c v => by rw [mulVec_mulVec, c.eq, mulVec_mulVec]
  have hCommSubOne : ∀ i, Commute (B - 1) (T i) := fun i => (c1 i).sub_left (.one_left _)
  have key : ∀ (s : Finset (Fin (n + 1))) (w : Fin (n + 1) → Vec2 n F), (∀ i : Fin (n + 1), T i *ᵥ w i = w i ∨ i.1 ∉ s.image Fin.val) →
      ∑ i ∈ s, (B - 1) *ᵥ w i = 0 → ∀ i ∈ s, (B - 1) *ᵥ w i = 0 := fun s => by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert j s lt ih =>
      intro w f z
      have f' : ∀ i ∈ insert j s, T i *ᵥ w i = w i := fun i a => (f i).resolve_right (not_not.2 (Finset.mem_image_of_mem _ a))
      have hJNotMem : j ∉ s := fun a => (lt j a).false
      rw [Finset.sum_insert hJNotMem] at z
      have t : ∀ i ∈ s, (B - 1) *ᵥ w i = 0 := fun i a => by
        have := ih (fun i => T j *ᵥ w i - w i) (fun i => or_iff_not_imp_right.2 fun b => by
          obtain ⟨i', b, e⟩ := Finset.mem_image.1 (not_not.1 b)
          rw [mulVec_sub, hCommMulVec (c2 i j), f' i (Finset.mem_insert_of_mem (Fin.ext e ▸ b))]) (by
          simp only [mulVec_sub, hCommMulVec (hCommSubOne j), Finset.sum_sub_distrib, ← mulVec_sum, eq_neg_of_add_eq_zero_right z]
          rw [mulVec_neg, ← hCommMulVec (hCommSubOne j), f' j (Finset.mem_insert_self _ _), sub_self]) i a
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show i.1 < j.1 from lt i a)
        refine h2 _ (h1 ((d + 1) * K) (by positivity) _ ?_)
        rw [mulVec_sub, sub_eq_zero, show T j = B ^ ((d + 1) * K) * T i by
          rw [← (c1 i).pow_left _ |>.symm.eq, pow_mul, ← ((c.pow_right _).mul_left ((Commute.refl B).pow_pow _ _)).mul_pow,
            Matrix.mul_assoc, ← pow_add, ← add_assoc, ← hd], ← mulVec_mulVec, f' i (Finset.mem_insert_of_mem a)] at this
        rw [hCommMulVec (((Commute.refl B).sub_right (.one_right B)).pow_left _), this]
      rw [Finset.sum_eq_zero t, add_zero] at z
      exact Finset.forall_mem_insert _ _ _ |>.2 ⟨z, t⟩
  have li : LinearIndependent F fun i : Fin (n + 1) => (B - 1) *ᵥ v i := linearIndependent_iff'.2 fun s g z i a => by
    have := key s (fun i => g i • v i) (fun i => .inl (by
      obtain ⟨r, hr⟩ := hK i i.is_le
      simp only [T]
      rw [mulVec_smul, hr, pow_mul, pow_mulVec_fixed (v1 i i.is_le)])) (by simpa only [mulVec_smul] using z) i a
    rw [mulVec_smul, sub_mulVec, one_mulVec] at this
    exact (smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (v2 i i.is_le))
  simpa using li.fintype_card_le_finrank
end
section
variable {p n : ℕ} [hp : Fact p.Prime] {u : ℕ → SquareMatrix n ℤ} {γ : SquareMatrix n (HasBoundedProjectiveCoords p)}
omit hp in
theorem eval_mulVec (q : PrimesAwayFromP p) (a : SquareMatrix n (HasBoundedProjectiveCoords p)) (v : Vec2 n (HasBoundedProjectiveCoords p)) : (fun i => (a *ᵥ v) i q) = localMatrixProj q a *ᵥ fun i => v i q :=
  funext (RingHom.map_mulVec (Pi.evalRingHom (fun q : PrimesAwayFromP p => ℚ_[q.1.1]) q) a v)
omit hp in
theorem mulVec_adelicEmbed_eq_iff {a : SquareMatrix n (HasBoundedProjectiveCoords p)} {x y : Vec2 n ℚ} : a *ᵥ alpha_coroot p x = alpha_coroot p y ↔ ∀ q, localMatrixProj q a *ᵥ ratVecCast _ x = ratVecCast _ y :=
  ⟨fun h q => (eval_mulVec q a _).symm.trans (by rw [h]), fun h => funext fun i => funext fun q =>
    (congrFun (eval_mulVec q a (alpha_coroot p x)) i).trans (congrFun (h q) i)⟩
theorem approx_limit_norm_le (hTaggedLimit : HasTaggedMatrixLimit u γ) (q : PrimesAwayFromP p) (j : ℕ) (a : Vec2 n ℤ) :
    ‖ratVecCast ℚ_[q.1.1] (matrixCentralizer (u (q.1.1 ^ j) *ᵥ a)) - localMatrixProj q γ *ᵥ ratVecCast _ (matrixCentralizer a)‖ ≤ ‖(q.1.1 : ℚ_[q.1.1])‖ ^ j := by
  have := (componentBounded_iff_entrywiseBounded.1 (congruentMod_iff_entry_bounds.1 (hTaggedLimit _ (pow_pos q.1.2.pos j) (K.wittAdditionPullback hp.out q j)) q)).mul_vec_eq_of_cm_fixed_torsion (norm_nonneg _) (ratVecCast _ (matrixCentralizer a))
  rw [map_sub, sub_mulVec, Nat.cast_pow, norm_pow] at this
  rw [LinearGroup.int_cast_mulVec_rat, ← ratCast_mulVec2]
  exact this.trans (mul_le_of_le_one_right (by positivity) (by simpa using (card_le_iff_exists (l := q.1.1) (b := a) (j := 0)).1 (by simp)))
omit hp in
theorem ratCast_intCast_sub {F : Type} [Field F] [CharZero F] (a b : Vec2 n ℤ) : ratVecCast F (matrixCentralizer (a - b)) = ratVecCast F (matrixCentralizer a) - ratVecCast F (matrixCentralizer b) :=
  funext fun i => by simp [ratVecCast, matrixCentralizer]
theorem limit_preserves_ambientCone {U : RationalSubspace n} (c : IsModularlyIntertwined u U U) (hTaggedLimit : HasTaggedMatrixLimit u γ) (q : PrimesAwayFromP p) : ∀ x ∈ baseChangeSpan _ U, localMatrixProj q γ *ᵥ x ∈ baseChangeSpan _ U :=
  mulVec_mem_of_span _ fun x hx => by
    obtain ⟨d, A, -, d0, e, -⟩ := LinearGroup.exists_common_denominator_vec x x
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ_[q.1.1]) ≠ 0), ← mulVec_smul,
      show (d : ℚ_[q.1.1]) • ratVecCast _ x = ratVecCast _ (matrixCentralizer A) from funext fun i => by simp [e, ratVecCast]]
    refine (baseChangeSpan ℚ_[q.1.1] U).closed_of_finiteDimensional.closure_subset (Metric.mem_closure_iff.2 fun ε h => ?_)
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one h (Padic.norm_p_lt_one (p := q.1.1))
    obtain ⟨b, b1, b2⟩ := c _ (pow_pos q.1.2.pos j) A (e ▸ U.smul_mem _ hx)
    have := card_le_iff_exists.1 fun i => Nat.cast_pow (α := ℤ) q.1.1 j ▸ b2 i
    rw [ratCast_intCast_sub, ← dist_eq_norm] at this
    exact ⟨_, ratCast_mem_ambientCone b1, ((IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le
      ((dist_eq_norm' _ _).trans_le (approx_limit_norm_le hTaggedLimit q j A)) this)).trans_lt hj⟩
theorem localImage_sub_one_bounded (hTaggedLimit : HasTaggedMatrixLimit u γ) (q : PrimesAwayFromP p) (h : sameValueAt q.1.1 (u q.1.1) 1) : centralizerAlgebra ‖(q.1.1 : ℚ_[q.1.1])‖ (localMatrixProj q γ - 1) := by
  choose k hk using h
  have := (congruentMod_iff_entry_bounds.1 (hTaggedLimit _ q.1.2.pos (pow_one q.1.1 ▸ K.wittAdditionPullback hp.out q 1)) q).symm.trans (congruentMod_iff_entry_bounds.1 (congruentMod_of_eqv hp.out (β := 1)
    ⟨0, .of k, Matrix.ext fun i j => by
      simpa [Transfer4.queryKey, Matrix.one_apply] using congrArg (Int.cast : ℤ → ℚ) (hk i j)⟩) q)
  rwa [componentBounded_iff_entrywiseBounded, adelic_map_one, map_sub, map_one] at this
end
theorem limit_component_fixes {D : Datum2} {p : ℕ} [Fact p.Prime] {u γ t} (q : PrimesAwayFromP p) (hTaggedLimit : HasTaggedMatrixLimit u γ) (hFlatRep : SourceHypotheses.weightedSimplex (D := D) q.1.1 u t) {a b}
    (a1 : ad D.L _ (ratVecCast _ (matrixCentralizer t)) *ᵥ a = 0) (b1 : ad D.L _ (ratVecCast _ (matrixCentralizer t)) *ᵥ b = 0) (a2 : localMatrixProj q γ *ᵥ a = a) (b2 : localMatrixProj q γ *ᵥ b = b) :
    ad D.L _ a *ᵥ b = 0 := by
  obtain ⟨m, hFlatRep⟩ := hFlatRep
  have az : ∀ x : Vec2 D.n ℤ, LinearGroup.queryKey (ad D.L ℤ x) = ad D.L ℚ (matrixCentralizer x) := fun x => Matrix.ext fun i j => by
    simp [ad, matrixCentralizer, Matrix.sum_apply, -zsmul_eq_mul]
  have hrZeroCond : 0 < ‖(q.1.1 : ℚ_[q.1.1])‖ := K.pos_self_pairing q q.1.2.pos
  have k : ∀ {a}, ad D.L _ (ratVecCast _ (matrixCentralizer t)) *ᵥ a = 0 → localMatrixProj q γ *ᵥ a = a → ∃ N : ℚ_[q.1.1], N ≠ 0 ∧ ∀ j : ℕ, ∃ x, ad D.L ℤ t *ᵥ x = 0 ∧
      (∀ i, (q.1.1 : ℤ) ^ j ∣ (u (q.1.1 ^ j) *ᵥ x - x) i) ∧ ‖N • a - ratVecCast _ (matrixCentralizer x)‖ ≤ ‖(q.1.1 : ℚ_[q.1.1])‖ ^ j := fun {a} a1 a2 => by
    obtain ⟨N, hPos13, h⟩ := auxiliary_bound_of_function_estimate (LinearMap.ker (ad D.L ℚ (matrixCentralizer t)).mulVecLin) (a := a) (mem_span_iff_functionals.2 fun φ => by
      rw [LinearMap.mem_ker, mulVecLin_apply, comp_mulVec3, ← ad_ratCast2, a1]; exact funext fun _ => map_zero φ)
    refine ⟨N, Nat.cast_ne_zero.2 hPos13.ne', fun j => (h _ (pow_pos hrZeroCond j)).imp fun x h => ⟨LinearGroup.intCastVec_injective (by
      rw [LinearGroup.int_cast_mulVec_rat, az, LinearGroup.cast_zero4]; exact h.1), card_le_iff_exists.2 ?_, h.2⟩⟩
    have := ((componentBounded_iff_entrywiseBounded.1 (hTaggedLimit.int (q := q))).mul_vec_eq_of_cm_fixed_torsion one_pos.le _).trans ((one_mul _).trans_le h.2)
    rw [mulVec_sub, mulVec_smul, a2] at this
    rw [ratCast_intCast_sub, ← dist_eq_norm]
    exact (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le ((dist_eq_norm _ _).trans_le (approx_limit_norm_le hTaggedLimit q j x))
      ((IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le ((dist_eq_norm' _ _).trans_le this) ((dist_eq_norm _ _).trans_le h.2))))
  obtain ⟨N, hPos13, ha⟩ := k a1 a2
  obtain ⟨N', hNNeZero, hb⟩ := k b1 b2
  refine (smul_eq_zero_iff_right (mul_ne_zero hPos13 hNNeZero)).1 (eq_zero_of_norm_le_mul_pow (r := ‖N' • b‖ + 2) fun j => ?_)
  obtain ⟨x, x1, hXBound, hXSpec⟩ := ha (j + m)
  obtain ⟨y, hOneLeY, y2, hYSpec⟩ := hb (j + m)
  have le := pow_le_pow_of_le_one hrZeroCond.le (norm_natCast_le_one5 q _) (Nat.le_add_right j m)
  have h1 := card_le_iff_exists.1 (hFlatRep x y j x1 hOneLeY fun i => ⟨hXBound i, y2 i⟩)
  rw [LinearGroup.int_cast_mulVec_rat, az, ← ratCast_mulVec2, ← ad_ratCast2] at h1
  have h2 := ((entrywiseBounded_ad D.L _).mul_vec_eq_of_cm_fixed_torsion (norm_nonneg _) (N' • b)).trans (mul_le_mul_of_nonneg_right (hXSpec.trans le) (norm_nonneg _))
  have h3 := ((entrywiseBounded_ad D.L (ratVecCast _ (matrixCentralizer x))).mul_vec_eq_of_cm_fixed_torsion (norm_nonneg _) _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (by simpa using (card_le_iff_exists (l := q.1.1) (b := x) (j := 0)).1 (by simp))).trans (hYSpec.trans le))
  refine (le_of_eq_of_le (congrArg norm ?_) norm_add₃_le).trans ((add_le_add_three h2 h3 h1).trans_eq (by ring))
  rw [ad_sub, ad_smul, sub_mulVec, mulVec_sub, smul_mulVec, mulVec_smul _ N', smul_smul]
  abel
theorem transport_preserves_admissible (energyBounds : F.SubvarietyBasicProperties) (hMinimalLie : F.MinimalLieDomainProperties) (hAuxGen : LinearGroup.SelfCorrespondencePreservesLeafSpace) (hStabFixes : StabilizerFixesCentralizerModLevel) : TransportPreservesAdmissible := by
  intro D C σ y u U m a
  obtain ⟨u', w, -⟩ := (LinearGroup.inverse_matching_holds D (LinearGroup.correspondenceOfDatum C) σ y y u m).1
  have o := compatible_of_admissible a
  obtain ⟨V, l, t, e⟩ := (hMinimalLie D U y).1 o
  have q : project2 V ⊓ D.pp y = project2 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (realSpan_le_realSpan_iff.2 l)) (by
    rw [finrank_inf_pp_eq_two_mul o, finrank_inf_pp_eq_two_mul t.1]; exact Nat.mul_le_mul_left 2 ((energyBounds D U y o).2.1 V t.1 e.ge).1)
  obtain ⟨H, h⟩ : ∃ H : RationalSubspace D.n, ∀ z, z ∈ H ↔ ad D.L ℝ y *ᵥ countable_algebraicClosure_rat z = 0 :=
    ⟨LinearMap.ker ((ad D.L ℝ y).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  have s : U = V ⊔ U ⊓ H := le_antisymm (fun z k => by
    obtain ⟨b, b1, b2⟩ := exists_killing_orthogonal_projection V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
      (congrFun (killing_nondegenerate_on_real_span t.1 _ (cast_mem_realSpan a) (killing_orthogonal_extends_to_real_span k)) j)) z
    have c := sub_mem k (l b1)
    exact Submodule.mem_sup.2 ⟨b, b1, z - b, ⟨c, (h _).2 (killing_nondegenerate_on_real_span t.1 _ (q.ge ⟨o.2.2 _ c, _, rfl⟩).1 fun x r => by
      rw [killing_ad_mulVec_left, killing_orthogonal_extends_to_real_span b2 _ (ad_mulVec_mem_of_generators t.1.2.2 x r), neg_zero])⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  exact (congrArg₂ (IsModularlyIntertwined u) s s).mpr ((LinearGroup.k D u u' w _ _ (hAuxGen D _ σ y u V m t)).2.1 (U ⊓ H) (U ⊓ H)
    fun N p a k => ⟨a, k, fun i => hStabFixes D _ σ y u m a ((h _).1 k.2) N i p⟩).2


end PureShimura2.LatticeModel
