/- Reading edition
Develops the embedding of rational matrices into products of ℚ_q over primes q ≠ p,
proving ring homomorphism and injectivity facts, entrywise norm bounds, and that matrices
congruent at all admissible levels coincide.
-/

import P.PureShimura.T.TorusCentralizerAndCoreReduction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2
open Transfer4 (logT Eqv queryKey Lower2)
variable {p n : ℕ}
abbrev PrimesAwayFromP (p : ℕ) := {q : Nat.Primes // q.1 ≠ p}
def diagonalRatCastHom (p : ℕ) : ℚ →+* HasBoundedProjectiveCoords p := Pi.ringHom fun _ => Rat.castHom _
theorem adelic_map_eq_mapMatrix (α : SquareMatrix n ℚ) : auxWidth p α = (diagonalRatCastHom p).mapMatrix α := rfl
theorem adelic_map_mul (α β : SquareMatrix n ℚ) : auxWidth p (α * β) = auxWidth p α * auxWidth p β := map_mul (diagonalRatCastHom p).mapMatrix α β
theorem adelic_map_one : auxWidth p (1 : SquareMatrix n ℚ) = 1 := map_one (diagonalRatCastHom p).mapMatrix
theorem adelic_map_pow (α : SquareMatrix n ℚ) (k : ℕ) : auxWidth p (α ^ k) = auxWidth p α ^ k := map_pow (diagonalRatCastHom p).mapMatrix α k
theorem adelic_map_sub (α β : SquareMatrix n ℚ) : auxWidth p (α - β) = auxWidth p α - auxWidth p β := map_sub (diagonalRatCastHom p).mapMatrix α β
theorem adelic_map_mulVec (α : SquareMatrix n ℚ) (x : Vec2 n ℚ) : auxWidth p α *ᵥ alpha_coroot p x = alpha_coroot p (α *ᵥ x) :=
  funext fun i => (RingHom.map_mulVec (diagonalRatCastHom p) α x i).symm
theorem exists_uniform_period_probe (p : ℕ) : Nonempty (PrimesAwayFromP p) := by
  obtain ⟨q, h, hq⟩ := Nat.exists_infinite_primes (p + 1)
  exact ⟨⟨⟨q, hq⟩, fun e => by simp only at e; omega⟩⟩
theorem ratToAdelic_injective : Function.Injective (diagonalRatCastHom p) := fun _ _ h => (exists_uniform_period_probe p).elim fun q => Rat.cast_injective (congrFun h q)
theorem ratVecEmbed_injective : Function.Injective (auxWidth p : SquareMatrix n ℚ → _) := Matrix.map_injective ratToAdelic_injective
theorem adelic_vec_injective : Function.Injective (alpha_coroot p : Vec2 n ℚ → _) := fun _ _ h => funext fun i => ratToAdelic_injective (congrFun h i)
theorem castIntMatrix_mul (A B : SquareMatrix n ℤ) : queryKey (A * B) = queryKey A * queryKey B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem int_matrix_cast_pow (A : SquareMatrix n ℤ) (k : ℕ) : queryKey (A ^ k) = queryKey A ^ k := map_pow (Int.castRingHom ℚ).mapMatrix A k
def densityProperty (q : PrimesAwayFromP p) (r : ℝ) (a : SquareMatrix n (HasBoundedProjectiveCoords p)) : Prop := ∀ i j, ‖a i j q‖ ≤ r
variable {q : PrimesAwayFromP p} {r s : ℝ} {a b a' b' : SquareMatrix n (HasBoundedProjectiveCoords p)} {M : ℕ}
theorem densityProperty.mul (h : densityProperty q r a) (h' : densityProperty q s b) (hr : 0 ≤ r) (hs : 0 ≤ s) : densityProperty q (r * s) (a * b) := fun i j => by
  rw [Matrix.mul_apply, Finset.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i k) (h' k j) (norm_nonneg _) hr)
theorem densityProperty.add (h : densityProperty q r a) (h' : densityProperty q r b) : densityProperty q r (a + b) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem densityProperty.neg2 (h : densityProperty q r a) : densityProperty q r (-a) := fun i j => (norm_neg _).trans_le (h i j)
theorem densityProperty.mono (h : densityProperty q r a) (e : r ≤ s) : densityProperty q s a := fun i j => (h i j).trans e
theorem densityProperty.symm (h : densityProperty q r (a - b)) : densityProperty q r (b - a) := neg_sub a b ▸ h.neg2
theorem densityProperty.trans (h : densityProperty q r (a - b)) (h' : densityProperty q r (b - b')) : densityProperty q r (a - b') := sub_add_sub_cancel a b b' ▸ h.add h'
theorem int_matrix_entries_norm_le_one (A : SquareMatrix n ℤ) : densityProperty q 1 (auxWidth p (queryKey A)) := fun i j =>
  (congrArg norm (Rat.cast_intCast (A i j))).trans_le (IsUltrametricDist.norm_intCast_le_one _ _)
theorem one_entries_norm_le_one : densityProperty q 1 (1 : SquareMatrix n (HasBoundedProjectiveCoords p)) := by
  have := int_matrix_entries_norm_le_one (q := q) (1 : SquareMatrix n ℤ)
  rwa [queryKey, Matrix.map_one _ Int.cast_zero Int.cast_one, adelic_map_one] at this
theorem densityProperty.densityOne_mul (h : densityProperty q 1 a) (h' : densityProperty q 1 b) : densityProperty q 1 (a * b) := one_mul (1 : ℝ) ▸ h.mul h' one_pos.le one_pos.le
theorem densityProperty.pow (h : densityProperty q 1 a) (k : ℕ) : densityProperty q 1 (a ^ k) := by
  induction k with
  | zero => exact pow_zero a ▸ one_entries_norm_le_one
  | succ k ih => exact pow_succ a k ▸ ih.densityOne_mul h
theorem densityProperty.computable_nat_mul (h : densityProperty q r (a - a')) (h' : densityProperty q r (b - b')) (hr : 0 ≤ r) (ha : densityProperty q 1 a) (hb : densityProperty q 1 b') :
    densityProperty q r (a * b - a' * b') := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by noncomm_ring]
  exact (one_mul r ▸ ha.mul h' one_pos.le hr).add (mul_one r ▸ h.mul hb hr one_pos.le)
theorem entry_bound_sub_self (hr : 0 ≤ r) : densityProperty q r (a - a) := fun i j => by simpa using hr
theorem densityProperty.pow7 (h : densityProperty q r (a - a')) (hr : 0 ≤ r) (ha : densityProperty q 1 a) (ha' : densityProperty q 1 a') (k : ℕ) : densityProperty q r (a ^ k - a' ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact entry_bound_sub_self hr
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.computable_nat_mul h hr (ha.pow k) ha'
theorem congruentMod_iff_entry_bounds : congruentModAwayFromP M a b ↔ ∀ q : PrimesAwayFromP p, densityProperty q ‖(M : ℚ_[q.1.1])‖ (a - b) := ⟨fun h q i j => h i j q, fun h i j q => h q i j⟩
theorem norm_natCast_le_one5 (q : PrimesAwayFromP p) (M : ℕ) : ‖(M : ℚ_[q.1.1])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ M
theorem norm_natCast_le_of_dvd (q : PrimesAwayFromP p) {M' : ℕ} (h : M ∣ M') : ‖(M' : ℚ_[q.1.1])‖ ≤ ‖(M : ℚ_[q.1.1])‖ := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one5 q k)
theorem densityProperty.entry_bound_one_of_close (h : densityProperty q r (a - b)) (hr : r ≤ 1) (hb : densityProperty q 1 b) : densityProperty q 1 a := sub_add_cancel a b ▸ (h.mono hr).add hb
theorem HasTaggedMatrixLimit.int {u : ℕ → SquareMatrix n ℤ} (h : HasTaggedMatrixLimit u a) : densityProperty q 1 a :=
  (congruentMod_iff_entry_bounds.1 (h 1 one_pos (Nat.coprime_one_left p)) q).symm.entry_bound_one_of_close (norm_natCast_le_one5 q 1) (int_matrix_entries_norm_le_one _)
theorem not_dvd_den_of_norm_le_one {x : ℚ} (h : ‖(x : ℚ_[q.1.1])‖ ≤ 1) : ¬ q.1.1 ∣ x.den := fun e => by
  have h1 : ‖((x.num : ℤ) : ℚ_[q.1.1])‖ < 1 := by
    rw [← Rat.cast_intCast, ← Rat.mul_den_eq_num, Rat.cast_mul, norm_mul, Rat.cast_natCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt ?_
    exact_mod_cast (Padic.norm_intCast_lt_one_iff (k := (x.den : ℤ))).2 (Int.natCast_dvd_natCast.2 e)
  exact q.1.2.one_lt.ne' (Nat.eq_one_of_dvd_coprimes x.reduced
    (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 h1)) e)
theorem exists_int_matrix_of_local_bound (S : Set (PrimesAwayFromP p)) (hM : 0 < M) {α : SquareMatrix n ℚ} (h : ∀ q ∈ S, densityProperty q ‖(M : ℚ_[q.1.1])‖ (auxWidth p α)) :
    ∃ (d : ℕ) (A : SquareMatrix n ℤ), 0 < d ∧ (∀ q ∈ S, ¬ q.1.1 ∣ d) ∧ (d : ℚ) • α = (M : ℚ) • queryKey A := by
  have h0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have h1 : ∀ i : Fin n × Fin n, ∃ k, ∏ j : Fin n × Fin n, (α j.1 j.2 / M).den = (α i.1 i.2 / M).den * k := fun i =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose k hk using h1
  refine ⟨_, .of fun i j => (α i j / M).num * k (i, j), Finset.prod_pos fun (j : Fin n × Fin n) (_ : j ∈ Finset.univ) => (α j.1 j.2 / M).den_pos, fun q hq e => ?_,
    Matrix.ext fun i j => ?_⟩
  · obtain ⟨j, -, e⟩ := (Prime.dvd_finset_prod_iff q.1.2.prime _).1 e
    refine not_dvd_den_of_norm_le_one ?_ e
    rw [Rat.cast_div, norm_div, Rat.cast_natCast]
    exact div_le_one_of_le₀ (h q hq j.1 j.2) (norm_nonneg _)
  · rw [hk (i, j)]
    simp only [queryKey, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, of_apply, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
      ← Rat.mul_den_eq_num]
    field_simp
theorem eqv_of_congr {α β : SquareMatrix n ℚ} (hM : 0 < M) (h : congruentModAwayFromP M (auxWidth p α) (auxWidth p β)) : Eqv p M α β := by
  obtain ⟨d, A, h0, h1, h2⟩ := exists_int_matrix_of_local_bound Set.univ hM (α := α - β) fun q _ => adelic_map_sub α β ▸ congruentMod_iff_entry_bounds.1 h q
  refine ⟨d.primeFactorsList.length, A, ?_⟩
  rw [← Nat.cast_pow, ← Nat.eq_prime_pow_of_unique_prime_dvd h0.ne' fun {l} hl e => by_contra fun e' =>
    h1 ⟨⟨l, hl⟩, e'⟩ trivial e, h2]
theorem hNormLeR (hp : p.Prime) (q : PrimesAwayFromP p) : ‖(p : ℚ_[q.1.1])‖ = 1 := (norm_natCast_le_one5 q p).antisymm (not_lt.1 fun h => q.2
  ((Nat.prime_dvd_prime_iff_eq q.1.2 hp).1 (Int.natCast_dvd_natCast.1 (Padic.norm_intCast_lt_one_iff.1 (by exact_mod_cast h)))))
theorem congruentMod_of_eqv (hp : p.Prime) {α β : SquareMatrix n ℚ} (h : Eqv p M α β) : congruentModAwayFromP M (auxWidth p α) (auxWidth p β) := fun i j q => by
  obtain ⟨k, A, e⟩ := h
  have := congrArg (fun x : ℚ => ‖(x : ℚ_[q.1.1])‖) (congrFun (congrFun e i) j)
  simp only [queryKey, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow, hNormLeR hp q,
    one_pow, one_mul, Rat.cast_intCast] at this
  rw [← adelic_map_sub]
  exact this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _))
theorem sameValueAt_of_congr {A B : SquareMatrix n ℤ} (hM : 0 < M) (hc : M.Coprime p) (h : congruentModAwayFromP M (auxWidth p (queryKey A)) (auxWidth p (queryKey B))) : sameValueAt M A B := fun i j => by
  obtain ⟨k, Z, e⟩ := eqv_of_congr hM h
  have := congrFun (congrFun e i) j
  simp only [queryKey, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.sub_apply] at this
  refine (Nat.isCoprime_iff_coprime.2 (hc.pow_right k)).dvd_of_dvd_mul_left ⟨Z i j, ?_⟩
  rw [Matrix.sub_apply]
  exact_mod_cast this
theorem eq_of_congruent_all_levels (hp : p.Prime) (h3 : 3 < p) (h : ∀ M, logT p M → congruentModAwayFromP M a b) : a = b := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => funext fun q => norm_le_zero_iff.1 ?_)
  refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := q.1.1))) fun k => ?_
  refine (h (3 * q.1.1 ^ k) ⟨Nat.mul_pos three_pos (pow_pos q.1.2.pos k), dvd_mul_right _ _,
    Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three hp).2 h3.ne) (((Nat.coprime_primes q.1.2 hp).2 q.2).pow_left k)⟩
    i j q).trans ((norm_natCast_le_of_dvd q (dvd_mul_left _ 3)).trans_eq ?_)
  rw [Nat.cast_pow, norm_pow]

end PureShimura2.LatticeModel
