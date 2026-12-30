module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open Polynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.Gate AbcNumberFields.V.Cover

section norm
variable {σ : Type}

private def coeffNorm (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeffNorm_add (P Q : MvPolynomial σ ℤ) :
    coeffNorm (P + Q) ≤ coeffNorm P + coeffNorm Q := by
  classical
  have hP : coeffNorm P = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  have hQ : coeffNorm Q = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  calc coeffNorm (P + Q) = ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_subset MvPolynomial.support_add fun a _ ha => by
          rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = coeffNorm P + coeffNorm Q := by rw [Finset.sum_add_distrib, hP, hQ]

private theorem coeffNorm_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeffNorm_add _ _).trans (Nat.add_le_add_left ih _)

private theorem coeffNorm_monomial (d : σ →₀ ℕ) (r : ℤ) :
    coeffNorm (MvPolynomial.monomial d r) = r.natAbs := by
  classical
  by_cases h : r = 0 <;> simp [coeffNorm, MvPolynomial.support_monomial, h]

private theorem coeffNorm_C (r : ℤ) :
    coeffNorm (MvPolynomial.C r : MvPolynomial σ ℤ) = r.natAbs := by
  rw [MvPolynomial.C_apply, coeffNorm_monomial]

private theorem coeffNorm_one : coeffNorm (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← MvPolynomial.C_1, coeffNorm_C]
  rfl

private theorem coeffNorm_natCast (n : ℕ) : coeffNorm (n : MvPolynomial σ ℤ) = n := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), coeffNorm_C, Int.natAbs_natCast]

private theorem coeffNorm_neg (P : MvPolynomial σ ℤ) : coeffNorm (-P) = coeffNorm P := by
  simp [coeffNorm, MvPolynomial.support_neg]

private theorem coeffNorm_mul (P Q : MvPolynomial σ ℤ) :
    coeffNorm (P * Q) ≤ coeffNorm P * coeffNorm Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [MvPolynomial.monomial_mul_monomial]
  rw [h]
  refine (coeffNorm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => coeffNorm_sum_le _ _).trans_eq ?_
  simp only [coeffNorm_monomial, Int.natAbs_mul]
  rw [coeffNorm, coeffNorm, Finset.sum_mul_sum]

private theorem coeffNorm_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNorm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, coeffNorm_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (coeffNorm_mul _ _).trans (Nat.mul_le_mul_left _ ih)

end norm

section polynomials
variable (N : ℕ)

private def coeffVar (j : ℕ) : MvPolynomial (Fin N) ℤ :=
  if h : j < N then MvPolynomial.X ⟨j, h⟩ else if j = N then 1 else 0

private def revCoeff (j : ℕ) : MvPolynomial (Fin N) ℤ := if j ≤ N then coeffVar N (N - j) else 0

private def powerSumPoly : ℕ → MvPolynomial (Fin N) ℤ
  | 0 => N
  | m + 1 => -((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * revCoeff N (m + 1) -
      ∑ i ∈ Finset.range m, revCoeff N (i + 1) * powerSumPoly (m - i)

private def weightSumPoly (E : ℕ) : MvPolynomial (Fin N) ℤ :=
  ∑ f : Fin E → Fin (N + 1),
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * coeffVar N (f t + 1)) *
      powerSumPoly N (∑ t, ((f t : ℕ) + 1))

end polynomials

section evaluation
open AbcNumberFields.V.Cover
variable {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S)

private theorem coeff_prod_X_sub_C {k : ℕ} (hk : k ≤ N) :
    (∏ i, (X - C (ε i))).coeff k =
      (-1) ^ (N - k) * (Finset.univ.val.map ε).esymm (N - k) := by
  have h : ∏ i, (X - C (ε i)) = ((Finset.univ.val.map ε).map fun t => X - C t).prod := by
    rw [Multiset.map_map]
    rfl
  rw [h, Multiset.prod_X_sub_C_coeff _ (by simpa using hk)]
  simp

private theorem natDegree_prod_X_sub_C_le : (∏ i, (X - C (ε i))).natDegree ≤ N :=
  (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => natDegree_X_sub_C_le (ε i)).trans (by simp)

private theorem aeval_coeffVar (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (coeffVar N j) =
      (∏ i, (X - C (ε i))).coeff j := by
  unfold coeffVar
  split_ifs with h h'
  · simp
  · subst h'
    rw [coeff_prod_X_sub_C ε le_rfl]
    simp
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt
      ((natDegree_prod_X_sub_C_le ε).trans_lt (by omega))]

private theorem esymm_eq_zero {j : ℕ} (hj : N < j) : (Finset.univ.val.map ε).esymm j = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using hj)]
  simp

private theorem aeval_revCoeff (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (revCoeff N j) =
      (-1) ^ j * (Finset.univ.val.map ε).esymm j := by
  unfold revCoeff
  split_ifs with h
  · rw [aeval_coeffVar, coeff_prod_X_sub_C ε (Nat.sub_le N j), Nat.sub_sub_self h]
  · rw [map_zero, esymm_eq_zero ε (by omega), mul_zero]

private theorem sum_antidiagonal_Ioo {M : Type} [AddCommMonoid M] (m : ℕ) (F : ℕ × ℕ → M) :
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) with a.1 ∈ Set.Ioo 0 (m + 1), F a =
      ∑ i ∈ Finset.range m, F (i + 1, m - i) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Set.mem_Ioo, lt_self_iff_false, false_and, and_false, ite_false, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.mp hi]

private theorem newton (m : ℕ) :
    ∑ i, ε i ^ (m + 1) =
      -((m + 1 : ℕ) : S) * ((-1) ^ (m + 1) * (Finset.univ.val.map ε).esymm (m + 1)) -
        ∑ i ∈ Finset.range m,
          (-1) ^ (i + 1) * (Finset.univ.val.map ε).esymm (i + 1) * ∑ l, ε l ^ (m - i) := by
  have h := congrArg (MvPolynomial.aeval ε)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℤ (m + 1) m.succ_pos)
  rw [sum_antidiagonal_Ioo] at h
  simp only [MvPolynomial.psum, map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  rw [h]
  ring

private theorem aeval_powerSumPoly (k : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (powerSumPoly N k) =
      ∑ i, ε i ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [powerSumPoly]
    | succ m =>
      rw [powerSumPoly, newton ε m]
      simp only [map_sub, map_mul, map_neg, map_natCast, map_sum, aeval_revCoeff]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih (m - i) (by omega)]

private theorem weight_eq_sum (j : Fin N) :
    weight ε j = ∑ n : Fin (N + 1), (((n : ℕ) + 1 : ℕ) : S) *
      (∏ i, (X - C (ε i))).coeff ((n : ℕ) + 1) * ε j ^ ((n : ℕ) + 1) := by
  have hd : (derivative (∏ i, (X - C (ε i)))).natDegree < N + 1 :=
    (natDegree_derivative_le _).trans_lt (by have := natDegree_prod_X_sub_C_le ε; omega)
  rw [weight, eval_eq_sum_range' hd, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

private theorem isWeightSum_weightSumPoly (E : ℕ) : IsWeightSum E (weightSumPoly N E) := by
  intro S _ ε
  simp only [weightSumPoly, map_sum, map_mul, map_prod, map_natCast, aeval_coeffVar,
    aeval_powerSumPoly, weight_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.prod_const E, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end evaluation

section bounds
variable (N : ℕ)

private theorem totalDegree_natCast (n : ℕ) : (n : MvPolynomial (Fin N) ℤ).totalDegree = 0 := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin N) ℤ), MvPolynomial.totalDegree_C]

private theorem totalDegree_coeffVar (j : ℕ) : (coeffVar N j).totalDegree ≤ 1 := by
  unfold coeffVar
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · simp
  · simp

private theorem coeffNorm_coeffVar (j : ℕ) : coeffNorm (coeffVar N j) ≤ 1 := by
  unfold coeffVar
  split_ifs
  · rw [MvPolynomial.X, coeffNorm_monomial]
    rfl
  · rw [coeffNorm_one]
  · simp [coeffNorm]

private theorem totalDegree_revCoeff (j : ℕ) : (revCoeff N j).totalDegree ≤ 1 := by
  unfold revCoeff
  split_ifs
  · exact totalDegree_coeffVar N _
  · simp

private theorem coeffNorm_revCoeff (j : ℕ) : coeffNorm (revCoeff N j) ≤ 1 := by
  unfold revCoeff
  split_ifs
  · exact coeffNorm_coeffVar N _
  · simp [coeffNorm]

private theorem totalDegree_powerSumPoly (k : ℕ) : (powerSumPoly N k).totalDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [powerSumPoly, totalDegree_natCast]
    | succ m =>
      rw [powerSumPoly]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_neg, totalDegree_natCast]
        have := totalDegree_revCoeff N (m + 1)
        omega
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := totalDegree_revCoeff N (i + 1)
        have h2 := ih (m - i) (by omega)
        omega

private theorem coeffNorm_powerSumPoly (k : ℕ) :
    coeffNorm (powerSumPoly N k) ≤ (N + 1) * (k + 1).factorial := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [powerSumPoly, coeffNorm_natCast]
    | succ m =>
      have hsum : coeffNorm (∑ i ∈ Finset.range m, revCoeff N (i + 1) * powerSumPoly N (m - i)) ≤
          m * ((N + 1) * (m + 1).factorial) := by
        refine (coeffNorm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
          ((N + 1) * (m + 1).factorial) fun i hi => ?_).trans (by simp))
        refine (coeffNorm_mul _ _).trans ?_
        calc coeffNorm (revCoeff N (i + 1)) * coeffNorm (powerSumPoly N (m - i))
            ≤ 1 * ((N + 1) * (m - i + 1).factorial) :=
              Nat.mul_le_mul (coeffNorm_revCoeff N _) (ih _ (by omega))
          _ ≤ (N + 1) * (m + 1).factorial := by
              rw [one_mul]
              exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
      have hfirst :
          coeffNorm (-((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * revCoeff N (m + 1)) ≤ m + 1 := by
        refine (coeffNorm_mul _ _).trans ?_
        rw [coeffNorm_neg, coeffNorm_natCast]
        simpa using Nat.mul_le_mul_left (m + 1) (coeffNorm_revCoeff N (m + 1))
      rw [powerSumPoly, sub_eq_add_neg]
      refine (coeffNorm_add _ _).trans ?_
      rw [coeffNorm_neg, Nat.factorial_succ (m + 1)]
      have hf := Nat.self_le_factorial (m + 1)
      generalize (m + 1).factorial = F at hf hsum ⊢
      nlinarith

private theorem term_bounds {E : ℕ} (f : Fin E → Fin (N + 1)) :
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * coeffVar N (f t + 1)).totalDegree ≤ E ∧
      coeffNorm (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * coeffVar N (f t + 1)) ≤
        (N + 1) ^ E ∧ ∑ t, ((f t : ℕ) + 1) ≤ E * (N + 1) := by
  refine ⟨(MvPolynomial.totalDegree_finsetProd _ _).trans ?_,
    (coeffNorm_prod_le _ _).trans ?_, (Finset.sum_le_card_nsmul _ _ (N + 1) fun t _ => ?_).trans ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by simp)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [totalDegree_natCast, zero_add]
    exact totalDegree_coeffVar N _
  · refine (Finset.prod_le_pow_card _ _ (N + 1) fun t _ => ?_).trans (by simp)
    refine (coeffNorm_mul _ _).trans ?_
    rw [coeffNorm_natCast]
    have := (f t).isLt
    have := coeffNorm_coeffVar N ((f t : ℕ) + 1)
    nlinarith
  · exact Nat.succ_le_of_lt (f t).isLt
  · simp

private theorem totalDegree_weightSumPoly (E : ℕ) :
    (weightSumPoly N E).totalDegree ≤ E + E * (N + 1) := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ => ?_)
  obtain ⟨h1, -, h3⟩ := term_bounds N f
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := totalDegree_powerSumPoly N (∑ t, ((f t : ℕ) + 1))
  omega

private theorem coeffNorm_weightSumPoly (E : ℕ) :
    coeffNorm (weightSumPoly N E) ≤
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) := by
  refine (coeffNorm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
    ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) fun f _ => ?_).trans (by simp))
  obtain ⟨-, h2, h3⟩ := term_bounds N f
  refine (coeffNorm_mul _ _).trans (Nat.mul_le_mul h2 ?_)
  exact (coeffNorm_powerSumPoly N _).trans
    (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.succ_le_succ h3)))

private theorem weightSum_bound (N E : ℕ) :
    E + E * (N + 1) ≤ (N + E + 2) ^ 5 ∧
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) ≤
        2 ^ (N + E + 2) ^ 5 := by
  have hN : N + 1 ≤ N + E + 2 := by omega
  have hE : E + 1 ≤ N + E + 2 := by omega
  have hA : (N + 1) * E ≤ (N + E + 2) * (N + E + 2) := Nat.mul_le_mul hN (by omega)
  have hK : E * (N + 1) + 1 ≤ (N + E + 2) * (N + E + 2) := by nlinarith
  have hKK : (E * (N + 1) + 1) * (E * (N + 1) + 1) ≤
      (N + E + 2) * (N + E + 2) * ((N + E + 2) * (N + E + 2)) := Nat.mul_le_mul hK hK
  generalize hc : N + E + 2 = c at hN hE hA hK hKK ⊢
  have hc2 : 2 ≤ c := by omega
  have h22 : 2 * 2 ≤ c * c := Nat.mul_le_mul hc2 hc2
  have hcc : 2 * c ≤ c * c := Nat.mul_le_mul_right c hc2
  have h44 : 4 * (c * c) ≤ c * c * (c * c) := Nat.mul_le_mul_right (c * c) h22
  have h4 : 2 * (c * c) + c ≤ c * c * (c * c) := by linarith
  have h5 : c * c * (c * c) * 2 ≤ c ^ 5 := by
    have : c ^ 5 = c * c * (c * c) * c := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ hc2
  refine ⟨by nlinarith, ?_⟩
  have h2 : ∀ n : ℕ, n ≤ 2 ^ n := fun n => Nat.lt_two_pow_self.le
  calc _ ≤ (2 ^ (N + 1)) ^ E * ((2 ^ (N + 1)) ^ E *
        (2 ^ (N + 1) * (2 ^ (E * (N + 1) + 1)) ^ (E * (N + 1) + 1))) := by
        gcongr
        · exact h2 _
        · exact h2 _
        · exact h2 _
        · exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (h2 _) _)
    _ = 2 ^ ((N + 1) * E + ((N + 1) * E +
        ((N + 1) + (E * (N + 1) + 1) * (E * (N + 1) + 1)))) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ c ^ 5 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private theorem add_two_pow_five_le_fair (a b : ℕ) : (b + 2) ^ 5 ≤ fair a b := by
  unfold fair
  calc (b + 2) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 5 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))

private theorem le_of_step {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (b : ℕ) : G b ≤ G' b := by
  obtain ⟨⟨hmono, hfair⟩, h9⟩ := h
  have hle : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (hfair x)
    unfold fair
    exact (by omega : x ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
  have hiter := hmono.monotone_iterate_of_le_map (hle b)
  calc G b = G^[1] b := rfl
    _ ≤ G^[9] b := hiter (by norm_num : 1 ≤ 9)
    _ ≤ G' b := h9 b

end bounds

theorem PolynomialLeaves.weights_holds : Leaf WeightSumWith := by
  intro a G G' hS N E
  have hG : (N + E + 2) ^ 5 ≤ G' (N + E) :=
    (add_two_pow_five_le_fair a (N + E)).trans ((hS.1.2 (N + E)).trans (le_of_step hS (N + E)))
  obtain ⟨hdeg, hnorm⟩ := weightSum_bound N E
  refine ⟨weightSumPoly N E, ⟨?_, ?_⟩, isWeightSum_weightSumPoly E⟩
  · exact (totalDegree_weightSumPoly N E).trans (hdeg.trans hG)
  · exact (coeffNorm_weightSumPoly N E).trans
      (hnorm.trans (Nat.pow_le_pow_right (by norm_num) hG))

end AbcNumberFields.V.Four
