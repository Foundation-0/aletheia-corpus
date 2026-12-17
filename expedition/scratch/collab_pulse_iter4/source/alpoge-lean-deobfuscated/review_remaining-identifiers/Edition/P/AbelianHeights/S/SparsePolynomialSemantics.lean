/- Reading edition
Verifies that lists of integer monomials implement polynomial arithmetic, differentiation,
substitution and equality testing, with explicit bounds on degrees and coefficients.
-/

module

public import P.AbelianHeights.C.CheckableSeparatingCoverCertificates

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

namespace SparsePoly

private def exponentFinsupp3 (n : ℕ) (e : List ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => e.getD i 0

private lemma exponent_vector_apply (n : ℕ) (e : List ℕ) (i : Fin n) : exponentFinsupp3 n e i = e.getD i 0 := rfl

private lemma term_eq_monomial (n : ℕ) (t : List ℕ × ℤ) :
    C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0 = monomial (exponentFinsupp3 n t.1) t.2 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  rfl

private lemma as_univariate_nil (n : ℕ) : toMvPolynomial2 n [] = 0 := by simp [toMvPolynomial2]

private lemma as_univariate_cons (n : ℕ) (t : List ℕ × ℤ) (c : SparsePoly) :
    toMvPolynomial2 n (t :: c) = C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0 + toMvPolynomial2 n c := by
  simp only [toMvPolynomial2, List.map_cons, List.sum_cons]

private lemma as_univariate_cons_monomial (n : ℕ) (t : List ℕ × ℤ) (c : SparsePoly) :
    toMvPolynomial2 n (t :: c) = monomial (exponentFinsupp3 n t.1) t.2 + toMvPolynomial2 n c := by
  rw [as_univariate_cons, term_eq_monomial]

private lemma as_univariate_append (n : ℕ) (p q : SparsePoly) :
    toMvPolynomial2 n (p ++ q) = toMvPolynomial2 n p + toMvPolynomial2 n q := by
  simp [toMvPolynomial2]

private lemma getD_map_range2 (m i : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).getD i 0 = if i < m then f i else 0 := by
  by_cases h : i < m <;> simp [List.getD_eq_getElem?_getD, h]

private lemma getD_unit_exponent (i j : ℕ) :
    (List.replicate i 0 ++ [1]).getD j 0 = if j = i then 1 else 0 := by
  rcases lt_trichotomy j i with h | rfl | h
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_replicate (x := 0) h]
    simp [h.ne]
  · rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    simp [h.ne']

private lemma getD_take_zero (e : List ℕ) (n j : ℕ) :
    (e.take n).getD j 0 = if j < n then e.getD j 0 else 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs <;> simp

private lemma getD_add_exponents (e f : List ℕ) (i : ℕ) :
    (addExponents e f).getD i 0 = e.getD i 0 + f.getD i 0 := by
  unfold addExponents
  rw [getD_map_range2]
  split_ifs with h
  · rfl
  · simp only [lt_max_iff, not_or, not_lt] at h
    rw [List.getD_eq_default _ _ h.1, List.getD_eq_default _ _ h.2]

private lemma exponent_vector_add (n : ℕ) (e f : List ℕ) :
    exponentFinsupp3 n (addExponents e f) = exponentFinsupp3 n e + exponentFinsupp3 n f := by
  ext i
  rw [Finsupp.add_apply, exponent_vector_apply, exponent_vector_apply, exponent_vector_apply, getD_add_exponents]

private lemma exponent_vector_single (n i : ℕ) (hi : i < n) :
    exponentFinsupp3 n (List.replicate i 0 ++ [1]) = Finsupp.single ⟨i, hi⟩ 1 := by
  ext j
  rw [exponent_vector_apply, getD_unit_exponent, Finsupp.single_apply]
  simp [Fin.ext_iff, eq_comm]

private lemma to_mv_polynomial_add (n : ℕ) (p q : SparsePoly) :
    (add p q).toMvPolynomial2 n = p.toMvPolynomial2 n + q.toMvPolynomial2 n :=
  as_univariate_append n p q

private lemma as_univariate_neg (n : ℕ) (p : SparsePoly) : (neg2 p).toMvPolynomial2 n = -p.toMvPolynomial2 n := by
  induction p with
  | nil => simp [neg2, as_univariate_nil]
  | cons t p ih =>
    have : neg2 (t :: p) = (t.1, -t.2) :: neg2 p := rfl
    rw [this, as_univariate_cons_monomial, ih, as_univariate_cons_monomial, neg_add, map_neg]

private lemma to_mv_polynomial_sub (n : ℕ) (p q : SparsePoly) :
    (sub2 p q).toMvPolynomial2 n = p.toMvPolynomial2 n - q.toMvPolynomial2 n := by
  rw [sub2, to_mv_polynomial_add, as_univariate_neg, sub_eq_add_neg]

private lemma as_univariate_map_mul_term (n : ℕ) (s : List ℕ × ℤ) (q : SparsePoly) :
    toMvPolynomial2 n (q.map fun t => (addExponents s.1 t.1, s.2 * t.2)) =
      monomial (exponentFinsupp3 n s.1) s.2 * toMvPolynomial2 n q := by
  induction q with
  | nil => simp [as_univariate_nil]
  | cons t q ih =>
    rw [List.map_cons, as_univariate_cons_monomial, as_univariate_cons_monomial, ih, mul_add, monomial_mul_monomial, exponent_vector_add]

private lemma to_mv_polynomial_mul (n : ℕ) (p q : SparsePoly) :
    (mul p q).toMvPolynomial2 n = p.toMvPolynomial2 n * q.toMvPolynomial2 n := by
  induction p with
  | nil => simp [mul, as_univariate_nil]
  | cons s p ih =>
    rw [mul, List.flatMap_cons, as_univariate_append, ← mul, ih, as_univariate_map_mul_term, as_univariate_cons_monomial, add_mul]

private lemma as_univariate_const (n : ℕ) (a : ℤ) : (const a).toMvPolynomial2 n = C a := by
  simp [const, toMvPolynomial2]

private lemma to_mv_polynomial_pow (n : ℕ) (p : SparsePoly) (k : ℕ) : (pow p k).toMvPolynomial2 n = p.toMvPolynomial2 n ^ k := by
  induction k with
  | zero => simp [pow, as_univariate_const]
  | succ k ih => rw [pow, to_mv_polynomial_mul, ih, pow_succ']

private lemma to_mv_polynomial_coord (n i : ℕ) (hi : i < n) : (coord3 i).toMvPolynomial2 n = X ⟨i, hi⟩ := by
  rw [coord3, as_univariate_cons_monomial, as_univariate_nil, add_zero, exponent_vector_single n i hi]
  rfl


private lemma exponent_vector_decrement (n i : ℕ) (hi : i < n) (e : List ℕ) :
    exponentFinsupp3 n ((List.range (max e.length (i + 1))).map
      (fun j => if j = i then e.getD j 0 - 1 else e.getD j 0)) =
      exponentFinsupp3 n e - Finsupp.single ⟨i, hi⟩ 1 := by
  ext j
  rw [exponent_vector_apply, getD_map_range2, Finsupp.tsub_apply, exponent_vector_apply, Finsupp.single_apply]
  have key : (⟨i, hi⟩ : Fin n) = j ↔ (j : ℕ) = i := by rw [Fin.ext_iff, eq_comm]
  simp only [key]
  by_cases hj : (j : ℕ) = i
  · simp [hj]
  · split_ifs with hl
    · simp
    · simp only [lt_max_iff, not_or, not_lt] at hl
      rw [List.getD_eq_default _ _ hl.1]
      simp

private lemma to_mv_polynomial_pderiv (n i : ℕ) (hi : i < n) (p : SparsePoly) :
    (SparsePoly.pderiv2 i p).toMvPolynomial2 n = MvPolynomial.pderiv ⟨i, hi⟩ (p.toMvPolynomial2 n) := by
  induction p with
  | nil => simp [SparsePoly.pderiv2, as_univariate_nil]
  | cons t p ih =>
    rw [SparsePoly.pderiv2, List.map_cons, ← SparsePoly.pderiv2, as_univariate_cons_monomial, as_univariate_cons_monomial, map_add, ih,
      MvPolynomial.pderiv_monomial, exponent_vector_decrement n i hi]
    rfl

private lemma to_mv_polynomial_trunc (n : ℕ) (p : SparsePoly) :
    (trunc n p).toMvPolynomial2 (n + 1) = rename Fin.castSucc (p.toMvPolynomial2 n) := by
  induction p with
  | nil => simp [trunc, as_univariate_nil]
  | cons t p ih =>
    rw [trunc, List.map_cons, ← trunc, as_univariate_cons, as_univariate_cons, ih, map_add]
    congr 1
    rw [Fin.prod_univ_castSucc]
    simp only [getD_take_zero, Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last, lt_irrefl,
      ite_false, pow_zero, mul_one, map_mul, rename_C, map_prod, map_pow, rename_X]

private lemma unit_exponent_term_eq_mul_X (n i : ℕ) (hi : i < n) (a : ℤ) :
    C a * ∏ j : Fin n, X j ^ (List.replicate i 0 ++ [1]).getD j 0 = C a * X ⟨i, hi⟩ := by
  have h := term_eq_monomial n (List.replicate i 0 ++ [1], a)
  simp only at h
  rw [h, exponent_vector_single n i hi, C_mul_X_eq_monomial]

private lemma as_univariate_linear_form (n : ℕ) (lam : List ℤ) (h : lam.length = n) :
    (linearForm8 lam).toMvPolynomial2 n = ∑ l : Fin n, C (lam.getD l 0) * X l := by
  subst h
  rw [linearForm8, ← List.map_coe_finRange_eq_range, List.map_map, Fin.sum_univ_def]
  unfold toMvPolynomial2
  rw [List.map_map]
  apply congrArg
  apply List.map_congr_left
  intro l _
  exact unit_exponent_term_eq_mul_X _ _ l.2 _

private lemma to_mv_polynomial_subst_last_linear_form (n : ℕ) (lam : List ℤ) (p : SparsePoly) (h : lam.length = n) :
    (substituteLinearForm n lam p).toMvPolynomial2 n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.toMvPolynomial2 (n + 1)) := by
  induction p with
  | nil => simp [substituteLinearForm, as_univariate_nil]
  | cons t p ih =>
    rw [substituteLinearForm, List.flatMap_cons, as_univariate_append, ← substituteLinearForm, ih, to_mv_polynomial_mul, to_mv_polynomial_pow,
      as_univariate_linear_form n lam h, as_univariate_cons, as_univariate_nil, add_zero, as_univariate_cons, map_add]
    congr 1
    rw [Fin.prod_univ_castSucc]
    simp only [getD_take_zero, Fin.is_lt, ite_true, Fin.val_castSucc, Fin.val_last, map_mul, aeval_C,
      map_prod, map_pow, aeval_X, Fin.lastCases_castSucc, Fin.lastCases_last, algebraMap_eq]
    rw [mul_assoc]

private lemma to_mv_polynomial_sum_products (n : ℕ) (l : List (SparsePoly × SparsePoly)) :
    (sumProducts l).toMvPolynomial2 n = (l.map fun x => x.1.toMvPolynomial2 n * x.2.toMvPolynomial2 n).sum := by
  induction l with
  | nil => simp [sumProducts, as_univariate_nil]
  | cons x l ih =>
    have : sumProducts (x :: l) = add (mul x.1 x.2) (sumProducts l) := rfl
    rw [this, to_mv_polynomial_add, to_mv_polynomial_mul, ih, List.map_cons, List.sum_cons]


private lemma coeff_as_univariate_cons (n : ℕ) (t : List ℕ × ℤ) (c : SparsePoly) (m : Fin n →₀ ℕ) :
    (toMvPolynomial2 n (t :: c)).coeff m = (if exponentFinsupp3 n t.1 = m then t.2 else 0) + (toMvPolynomial2 n c).coeff m := by
  rw [as_univariate_cons_monomial]
  simp [coeff_monomial]

private lemma exponents_eq_true_iff (n : ℕ) (e f : List ℕ) :
    ((List.range n).all fun i => e.getD i 0 == f.getD i 0) = true ↔
      exponentFinsupp3 n e = exponentFinsupp3 n f := by
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq, Finsupp.ext_iff, exponent_vector_apply]
  exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩

private lemma specialized_coeff_eq_coeff (n : ℕ) (c : SparsePoly) (e : List ℕ) :
    coeff6 n c e = (toMvPolynomial2 n c).coeff (exponentFinsupp3 n e) := by
  induction c with
  | nil => simp [coeff6, as_univariate_nil]
  | cons t c ih =>
    rw [coeff_as_univariate_cons, ← ih]
    unfold coeff6
    rw [List.filter_cons]
    by_cases h : exponentFinsupp3 n t.1 = exponentFinsupp3 n e
    · simp only [exponents_eq_true_iff, h, ↓reduceIte, List.map_cons, List.sum_cons]
    · simp only [exponents_eq_true_iff, h, ↓reduceIte, zero_add]

private lemma exists_term_of_coeff_ne_zero (n : ℕ) (c : SparsePoly) (m : Fin n →₀ ℕ)
    (h : (toMvPolynomial2 n c).coeff m ≠ 0) : ∃ t ∈ c, exponentFinsupp3 n t.1 = m := by
  induction c with
  | nil => simp [as_univariate_nil] at h
  | cons t c ih =>
    rw [coeff_as_univariate_cons] at h
    by_cases ht : exponentFinsupp3 n t.1 = m
    · exact ⟨t, List.mem_cons_self, ht⟩
    · simp only [ht, ↓reduceIte, zero_add] at h
      obtain ⟨s, hs, e⟩ := ih h
      exact ⟨s, List.mem_cons_of_mem _ hs, e⟩

private lemma eq_test_iff_to_mv_polynomial_eq (n : ℕ) (p q : SparsePoly) : polyEqCheck n p q = true ↔ p.toMvPolynomial2 n = q.toMvPolynomial2 n := by
  unfold polyEqCheck
  rw [List.all_eq_true]
  simp only [beq_iff_eq, specialized_coeff_eq_coeff]
  constructor
  · intro h
    ext m
    by_contra hNonzero
    have hCoeffNeOr : (toMvPolynomial2 n p).coeff m ≠ 0 ∨ (toMvPolynomial2 n q).coeff m ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hNonzero (h'.1.trans h'.2.symm)
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ p ++ q, exponentFinsupp3 n t.1 = m := by
      rcases hCoeffNeOr with h1 | h1
      · obtain ⟨t, ht, e⟩ := exists_term_of_coeff_ne_zero n p m h1
        exact ⟨t, List.mem_append_left _ ht, e⟩
      · obtain ⟨t, ht, e⟩ := exists_term_of_coeff_ne_zero n q m h1
        exact ⟨t, List.mem_append_right _ ht, e⟩
    exact hNonzero (h t ht)
  · intro h t _
    rw [h]

private lemma vars_allowed_of_check (n : ℕ) (ok : ℕ → Bool) (p : SparsePoly) (h : usesOnlyAllowed n ok p = true) :
    ∀ v ∈ (p.toMvPolynomial2 n).vars, ok v = true := by
  intro v hvVars
  rw [mem_vars_iff_mem_support] at hvVars
  obtain ⟨d, hd, hdSpec⟩ := hvVars
  obtain ⟨t, ht, rfl⟩ := exists_term_of_coeff_ne_zero n p d (mem_support_iff.1 hd)
  unfold usesOnlyAllowed at h
  rw [List.all_eq_true] at h
  have h1 := h t ht
  rw [List.all_eq_true] at h1
  have h2 := h1 v (List.mem_range.2 v.2)
  rw [Finsupp.mem_support_iff, exponent_vector_apply] at hdSpec
  rw [Bool.or_eq_true, beq_iff_eq] at h2
  exact h2.resolve_right hdSpec

private lemma degreeOf_lt_of_exponents_lt (n : ℕ) (i : Fin n) (d : ℕ) (p : SparsePoly) (hd : 0 < d)
    (h : ∀ t ∈ p, t.1.getD i 0 < d) : (p.toMvPolynomial2 n).degreeOf i < d := by
  rw [degreeOf_lt_iff hd]
  intro m hm
  obtain ⟨t, ht, rfl⟩ := exists_term_of_coeff_ne_zero n p m (mem_support_iff.1 hm)
  exact h t ht

private lemma sum_take_eq_sum_getD (e : List ℕ) (n : ℕ) : (e.take n).sum = ∑ i : Fin n, e.getD i 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.take_add_one, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, List.getD_eq_getElem?_getD]
    cases e[n]? <;> simp

private lemma total_degree_le_size (n : ℕ) (p : SparsePoly) :
    (p.toMvPolynomial2 n).totalDegree ≤ size n p := by
  unfold totalDegree
  apply Finset.sup_le
  intro m hm
  obtain ⟨t, ht, rfl⟩ := exists_term_of_coeff_ne_zero n p m (mem_support_iff.1 hm)
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [exponent_vector_apply]
  rw [← sum_take_eq_sum_getD]
  unfold size
  exact le_trans (Nat.le_add_right _ _) (List.le_sum_of_mem (List.mem_map_of_mem ht))

private lemma abs_coeff_le_size2 (n : ℕ) (p : SparsePoly) (a : Fin n →₀ ℕ) :
    |(p.toMvPolynomial2 n).coeff a| ≤ size n p := by
  induction p with
  | nil => simp [as_univariate_nil, size]
  | cons t p ih =>
    have hs : size n (t :: p) = (t.1.take n).sum + t.2.natAbs + size n p := by
      simp only [size, List.map_cons, List.sum_cons]
    rw [coeff_as_univariate_cons, hs, Nat.cast_add, Nat.cast_add]
    have h1 : |(if exponentFinsupp3 n t.1 = a then t.2 else 0)| ≤ (t.2.natAbs : ℤ) := by
      split_ifs
      · exact (Int.abs_eq_natAbs _).le
      · simp
    have h2 : (0 : ℤ) ≤ ((t.1.take n).sum : ℕ) := Nat.cast_nonneg _
    have h3 := abs_add_le (if exponentFinsupp3 n t.1 = a then t.2 else 0) ((toMvPolynomial2 n p).coeff a)
    linarith

end SparsePoly

open SparsePoly in
theorem sparse_polynomial_correctness : interpretationLemmas :=
  ⟨to_mv_polynomial_add, to_mv_polynomial_sub, to_mv_polynomial_mul, to_mv_polynomial_pow, as_univariate_const, to_mv_polynomial_coord, to_mv_polynomial_pderiv,
    fun n lam p h => to_mv_polynomial_subst_last_linear_form n lam p h, to_mv_polynomial_trunc, to_mv_polynomial_sum_products, eq_test_iff_to_mv_polynomial_eq,
    vars_allowed_of_check, fun n p => ⟨total_degree_le_size n p, abs_coeff_le_size2 n p⟩,
    fun n i d p hd h => degreeOf_lt_of_exponents_lt n i d p hd h⟩

end ArithmeticCore.AbelianHeights2
