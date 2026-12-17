/- Reading edition
Builds symmetric matrices squaring to sums of squares and bounds characteristic
coefficients for matrices with positive real spectrum, constructing integer polynomial
matrices whose square evaluates to q² times a given matrix.
-/

import P.PureShimura.Z.ZilberPinkSubdatumAndModularFormStatements
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.PolynomialMatrixSquareRoots
open Matrix Polynomial Finset

theorem exists_symm_matrix_sq_eq_sum_sq {R ι : Type} [CommRing R] (s : Finset ι) (x : ι → R) :
    ∃ r, 0 < r ∧ ∃ T : SquareMatrix r R, Tᵀ = T ∧ T * T = diagonal fun _ => ∑ i ∈ s, x i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 0, rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨r, hRPos13, T, h1, h2⟩ := ih
    refine ⟨r + r, by omega, reindex finSumFinEquiv finSumFinEquiv (fromBlocks T (x a • 1) (x a • 1) (-T)), ?_, ?_⟩
    · simp [transpose_reindex, fromBlocks_transpose, h1]
    · have : fromBlocks T (x a • 1) (x a • 1) (-T) * fromBlocks T (x a • 1) (x a • 1) (-T) =
          (∑ i ∈ insert a s, x i ^ 2) • (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) R) := by
        rw [← smul_one_eq_diagonal] at h2
        rw [fromBlocks_multiply, sum_insert ha, ← fromBlocks_one, fromBlocks_smul]
        congr 1 <;> simp [h2, smul_smul, add_smul, sq, add_comm]
      rw [reindex_apply, submatrix_mul_equiv, this, smul_one_eq_diagonal, submatrix_diagonal_equiv]
      rfl

theorem pow_bound_le_counting_bound {ι : Type} (P : MvPolynomial ι ℤ) : ∃ c : ℕ, ∀ (H : ℤ) (v : ι → ℤ), 2 ≤ H → (∀ i, |v i| ≤ H) →
    |MvPolynomial.eval v P| ≤ H ^ c := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨a.natAbs, fun H v h _ => by
      rw [MvPolynomial.eval_C, Int.abs_eq_natAbs]
      exact (Int.ofNat_le.2 Nat.lt_two_pow_self.le).trans (by push_cast; exact pow_le_pow_left₀ zero_le_two h _)⟩
  | add p q a b =>
    obtain ⟨c, a⟩ := a
    obtain ⟨d, b⟩ := b
    refine ⟨c + d + 1, fun H v h k => ?_⟩
    have := (a H v h k).trans (pow_le_pow_right₀ (by omega) (Nat.le_add_right c d))
    have := (b H v h k).trans (pow_le_pow_right₀ (by omega) (Nat.le_add_left d c))
    have := pow_pos (show 0 < H by omega) (c + d)
    rw [map_add, pow_succ]
    nlinarith [abs_add_le (MvPolynomial.eval v p) (MvPolynomial.eval v q)]
  | mul_X p i a =>
    obtain ⟨c, a⟩ := a
    exact ⟨c + 1, fun H v h k => by
      rw [map_mul, abs_mul, MvPolynomial.eval_X, pow_succ]
      exact mul_le_mul (a H v h k) (k i) (abs_nonneg _) (by positivity)⟩

theorem pairing5 {N : ℝ} (s : Multiset ℂ) (h : ∀ x ∈ s, x.im = 0 ∧ x.re < 0 ∧ -N ≤ x.re) (k : ℕ) : ∃ r : ℝ, 0 ≤ r ∧
    r ≤ (N + 1) ^ s.card ∧ (k = 0 → 0 < r) ∧ (s.map fun x => X - C x).prod.coeff k = (r : ℂ) := by
  induction s using Multiset.induction_on generalizing k with
  | empty => cases k with
    | zero => exact ⟨1, by simp⟩
    | succ k => exact ⟨0, by simp [coeff_one]⟩
  | cons a s ih =>
    obtain ⟨a1, a2, a3⟩ := h a (Multiset.mem_cons_self a s)
    replace ih := ih fun x m => h x (Multiset.mem_cons_of_mem m)
    have hAReal : a = (a.re : ℂ) := Complex.ext rfl a1
    obtain ⟨r, hRPos13, r1, r2, hCoeff14⟩ := ih k
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, sub_mul, coeff_sub, coeff_C_mul, hCoeff14]
    cases k with
    | zero => exact ⟨-a.re * r, by nlinarith, by nlinarith, fun _ => by nlinarith [r2 rfl], by
        rw [mul_coeff_zero, coeff_X_zero]; push_cast; rw [← hAReal]; ring⟩
    | succ k =>
      obtain ⟨t, t0, t1, -, hCoeffEq⟩ := ih k
      exact ⟨t - a.re * r, by nlinarith, by nlinarith, by simp, by rw [coeff_X_mul, hCoeffEq]; push_cast; rw [← hAReal]⟩

theorem scaled_adjoint_product_nonneg {m : ℕ} (β : SquareMatrix m ℤ) (N : ℕ) (h : ∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x.im = 0 ∧ 0 < x.re ∧ x.re ≤ N) :
    ∃ c : ℕ → ℕ, 0 < c 0 ∧ (∀ k, c k ≤ (N + 1) ^ m) ∧ ∀ n > m, ∑ k ∈ range n, (c k : ℤ) • (-β) ^ k = 0 := by
  let A := (-β).map (Int.castRingHom ℂ)
  have sp := IsAlgClosed.splits A.charpoly
  have k : ∀ k, ∃ c : ℕ, (k = 0 → 0 < c) ∧ c ≤ (N + 1) ^ m ∧ (-β).charpoly.coeff k = (c : ℤ) := fun k => by
    obtain ⟨r, hRPos13, r1, r2, hCoeff14⟩ := pairing5 (N := N) A.charpoly.roots (fun x hx => by
      have := h (-x) (by
        rw [← Set.mem_neg, spectrum.neg_eq, show -β.map _ = A from by ext; simp [A]]
        exact mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hx))
      simp only [Complex.neg_im, Complex.neg_re] at this
      exact ⟨by linarith, by linarith, by linarith⟩) k
    rw [← sp.eq_prod_roots_of_monic A.charpoly_monic, charpoly_map, coeff_map, eq_intCast] at hCoeff14
    rw [← sp.natDegree_eq_card_roots, charpoly_natDegree_eq_dim, Fintype.card_fin] at r1
    obtain rfl : r = ((-β).charpoly.coeff k : ℤ) := by exact_mod_cast hCoeff14.symm
    obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (-β).charpoly.coeff k by exact_mod_cast hRPos13)
    rw [hc] at r1 r2
    exact ⟨c, fun e => by exact_mod_cast r2 e, by exact_mod_cast r1, hc⟩
  choose c c0 c1 c2 using k
  refine ⟨c, c0 0 rfl, c1, fun n hn => ?_⟩
  rw [← aeval_self_charpoly (-β), aeval_eq_sum_range' (n := n) (by rwa [charpoly_natDegree_eq_dim, Fintype.card_fin])]
  simp only [c2]

theorem sum_range_two_mul_eq_even_add_odd {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ range (2 * n), f k = ∑ j ∈ range n, f (2 * j) + ∑ j ∈ range n, f (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]; abel

section
variable {R : Type} [CommRing R] (n : ℕ)
def ev (c : ℕ → R) : R[X] := ∑ j ∈ range n, C (c j) * X ^ (2 * j)
def geometricOddSeries (c d : ℕ → R) : R[X] := ∑ k ∈ range n, C (d (k + 1)) * (-ev n fun j => c (2 * j + 1)) ^ k
def quadrupleTermPolynomial (v : (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ) × Fin 4 → R) (p : (ℕ × ℕ) × Fin 4) : R[X] :=
  C (v (.inr p)) * X ^ (p.1.1 + p.1.2) * geometricOddSeries n (fun k => v (.inl (.inl k))) fun k => v (.inl (.inr k))
end

theorem exists_polynomial_square_root_matrix : polynomialMatrixSquareRoot := by
  intro m
  obtain ⟨r, hRPos13, T, T1, hTEq⟩ := exists_symm_matrix_sq_eq_sum_sq ((range (m + 1) ×ˢ range (m + 1)) ×ˢ univ) (quadrupleTermPolynomial (m + 1) (MvPolynomial.X (R := ℤ)))
  choose b hb using pow_bound_le_counting_bound (ι := (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ) × Fin 4)
  obtain ⟨d, hd⟩ := (Set.finite_range fun p : Fin r × Fin r => (T p.1 p.2).natDegree).bddAbove
  obtain ⟨e, he⟩ := (Set.finite_range fun p : Fin r × Fin r × Fin (d + 1) => b ((T p.1 p.2.1).coeff p.2.2)).bddAbove
  refine ⟨(4 * m + 1) * (m + 1) * (e + 1) + d, r, hRPos13, fun β N h => ?_⟩
  obtain ⟨c, c0, c1, c2⟩ := scaled_adjoint_product_nonneg β N h
  set E : ℤ[X] := ev (m + 1) fun j => c (2 * j) with hE
  set O : ℤ[X] := ev (m + 1) fun j => c (2 * j + 1) with hO
  have hEvalZero : aeval β (E - X * O) = 0 := by
    rw [← c2 (2 * (m + 1)) (by omega), sum_range_two_mul_eq_even_add_odd, hE, hO, ev, ev, mul_sum, map_sub, map_sum, map_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1 <;> refine sum_congr rfl fun j _ => ?_
    · rw [C_mul', map_smul, map_pow, aeval_X, (even_two_mul j).neg_pow]
    · rw [mul_left_comm, C_mul', map_smul, ← pow_succ', map_pow, aeval_X, (odd_two_mul_add_one j).neg_pow, smul_neg]
  have mp : ∀ p : ℤ[X], (aeval β p).map (Int.cast : ℤ → ℂ) = aeval (β.map (Int.cast : ℤ → ℂ)) (p.map (algebraMap ℤ ℂ)) :=
    fun p => by
      rw [aeval_map_algebraMap]
      exact (aeval_algHom_apply (Int.castRingHom ℂ).mapMatrix.toIntAlgHom β p).symm
  have hOneLe : 1 ≤ N + 2 := by omega
  obtain ⟨q, q0, hQBound, hQRel⟩ := scaled_adjoint_product_nonneg (aeval β O) ((N + 2) ^ (4 * m)) fun z hz => by
    haveI : Nontrivial (SquareMatrix m ℂ) := by_contra fun s => by
      rw [not_nontrivial_iff_subsingleton] at s
      simp at hz
    rw [mp, spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _)] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have z0 := spectrum.subset_polynomial_aeval _ ((E - X * O).map (algebraMap ℤ ℂ)) ⟨x, hx, rfl⟩
    rw [← mp, hEvalZero, Matrix.map_zero _ Int.cast_zero, spectrum.zero_eq, Set.mem_singleton_iff] at z0
    obtain ⟨x1, hXPos, hXRest⟩ := h x hx
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, x = t := ⟨x.re, Complex.ext rfl x1⟩
    have hEvalEq : ∀ f : ℕ → ℕ, eval (t : ℂ) ((ev (m + 1) fun j => (f j : ℤ)).map (algebraMap ℤ ℂ)) =
        ((∑ j ∈ range (m + 1), f j * t ^ (2 * j) : ℝ) : ℂ) := fun f => by simp [ev, Polynomial.map_sum, eval_finset_sum]
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_X, eval_sub, eval_mul, eval_X, hE, hO, hEvalEq] at z0
    simp only [hO, hEvalEq, Complex.ofReal_re, Complex.ofReal_im, true_and] at hXPos hXRest ⊢
    have hEvenOdd : ∑ j ∈ range (m + 1), (c (2 * j) : ℝ) * t ^ (2 * j) = t * ∑ j ∈ range (m + 1), c (2 * j + 1) * t ^ (2 * j) := by
      exact_mod_cast sub_eq_zero.1 z0
    refine ⟨(mul_pos_iff_of_pos_left hXPos).1 (hEvenOdd.symm.ge.trans_lt' (sum_pos' (fun j _ => by positivity) ⟨0, by simp, by simpa using c0⟩)), ?_⟩
    have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
    refine le_trans (sum_le_card_nsmul _ _ ((N + 2 : ℝ) ^ m * (N + 2) ^ (2 * m)) fun j hj =>
      mul_le_mul ?_ ?_ (pow_pos hXPos _).le (by positivity)) ?_
    · exact_mod_cast (c1 _).trans (Nat.pow_le_pow_left (by omega) m)
    · exact (pow_le_pow_left₀ hXPos.le (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by have := mem_range.1 hj; omega))
    · have : ((m + 1 : ℕ) : ℝ) ≤ (N + 2) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).trans_le (Nat.pow_le_pow_left (by omega) m)
      rw [card_range, nsmul_eq_mul, show 4 * m = m + (m + 2 * m) by omega]
      push_cast at this ⊢
      rw [pow_add, pow_add]
      exact mul_le_mul_of_nonneg_right this (by positivity)
  choose a₀ a₁ a₂ a₃ ha using fun p : ℕ × ℕ => Nat.sum_four_squares (c (2 * p.1) * c (2 * p.2 + 1))
  let w : (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ) × Fin 4 → ℕ := Sum.elim (Sum.elim c q) fun p => ![a₀ p.1, a₁ p.1, a₂ p.1, a₃ p.1] p.2
  set H := (N + 2) ^ ((4 * m + 1) * (m + 1)) with hH
  have hQLe : ∀ k, q k ≤ H := fun k => (hQBound k).trans (by
    have : (N + 2) ^ (4 * m) + 1 ≤ (N + 2) ^ (4 * m + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [hH, pow_mul _ (4 * m + 1)]
    exact (Nat.pow_le_pow_left this m).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
  have cH : ∀ k, c k ≤ H := fun k => (c1 k).trans ((Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right hOneLe (by nlinarith)))
  have hWLe : ∀ i, w i ≤ H := by
    rintro ((k | k) | ⟨p, s⟩)
    exacts [cH k, hQLe k, (Nat.pow_le_pow_iff_left two_ne_zero).1 (by
      have := ha p
      have := Nat.mul_le_mul (cH (2 * p.1)) (cH (2 * p.2 + 1))
      rw [sq H]
      fin_cases s <;> simp [w] <;> omega)]
  have H2 : 2 ≤ H := (Nat.le_add_left 2 N).trans (Nat.le_self_pow (by positivity) _)
  have HH : H ^ (e + 1) ≤ (N + 2) ^ ((4 * m + 1) * (m + 1) * (e + 1) + d) := by
    rw [hH, ← pow_mul]; exact Nat.pow_le_pow_right hOneLe (Nat.le_add_right _ _)
  let φ := mapRingHom (MvPolynomial.eval fun i => (w i : ℤ))
  refine ⟨T.map φ, q 0, q0, (hQLe 0).trans ((Nat.le_self_pow (by omega) H).trans HH), by rw [← transpose_map, T1],
    fun i j => ⟨natDegree_map_le.trans ((hd ⟨(i, j), rfl⟩).trans (Nat.le_add_left _ _)), fun s => ?_⟩, ?_⟩
  · change |((T i j).map _).coeff s| ≤ _
    rw [coeff_map]
    rcases lt_or_ge d s with l | l
    · rw [coeff_eq_zero_of_natDegree_lt ((hd ⟨(i, j), rfl⟩).trans_lt l), map_zero, abs_zero]; positivity
    · refine (hb _ H _ (by exact_mod_cast H2) fun i => by rw [Nat.abs_cast]; exact_mod_cast hWLe i).trans ?_
      exact_mod_cast (Nat.pow_le_pow_right (by omega) ((he ⟨(i, j, ⟨s, by omega⟩), rfl⟩).trans (Nat.le_succ e))).trans HH
  set R : ℤ[X] := geometricOddSeries (m + 1) (fun k => c k) fun k => q k with hR
  have hEvalZero2 : aeval β (O * R - C (q 0 : ℤ)) = 0 := by
    have := hQRel (m + 1 + 1) (by omega)
    rw [sum_range_succ'] at this
    rw [← neg_eq_zero, ← this, ← map_neg, neg_sub', ← neg_mul, hR, geometricOddSeries, ← hO, mul_sum, sub_neg_eq_add, map_add, map_sum, aeval_C,
      pow_zero, Algebra.algebraMap_eq_smul_one]
    congr 1
    exact sum_congr rfl fun k _ => by rw [mul_left_comm, C_mul', map_smul, ← pow_succ', map_pow, map_neg]
  have hPhiEq : φ (∑ p ∈ (range (m + 1) ×ˢ range (m + 1)) ×ˢ univ, quadrupleTermPolynomial (m + 1) MvPolynomial.X p ^ 2) = E * O * R ^ 2 := by
    have : ∀ p, φ (quadrupleTermPolynomial (m + 1) MvPolynomial.X p) = C (w (.inr p) : ℤ) * X ^ (p.1.1 + p.1.2) * R := fun p => by
      simp [φ, quadrupleTermPolynomial, geometricOddSeries, ev, hR, w, Polynomial.map_sum]
    rw [map_sum, hE, hO, ev, ev, sum_mul_sum, ← sum_product', sum_mul, sum_product]
    refine sum_congr rfl fun p _ => ?_
    have s := congrArg (fun n : ℕ => (C (n : ℤ) : ℤ[X])) (ha p)
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, map_add, map_pow, map_mul] at s
    simp only [map_pow, this, Fin.sum_univ_four, w, Sum.elim_inr, Matrix.cons_val]
    linear_combination (X ^ (2 * p.1) * X ^ (2 * p.2) * R ^ 2) * s
  rw [← Matrix.map_mul, hTEq, diagonal_map (map_zero _), diagonal_map (map_zero _), hPhiEq,
    show E * O * R ^ 2 = (E - X * O) * (O * R ^ 2) + (O * R - C (q 0 : ℤ)) * (X * (O * R + C (q 0 : ℤ))) + q 0 ^ 2 • X by
      simp only [map_natCast, nsmul_eq_mul, Nat.cast_pow]; ring,
    map_add, map_add, map_mul, hEvalZero, map_mul _ (_ - _), hEvalZero2, zero_mul, zero_mul, zero_add, zero_add, map_nsmul, aeval_X]
end PureShimura2.SubdataAndModularForms.PolynomialMatrixSquareRoots
