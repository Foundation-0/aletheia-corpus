/- Reading edition
Expands monic quotients and remainders into contributions from powers of X and uses their
recurrences to bound coefficient sizes and polynomial sizes.
-/

module
public import P.Arithmetic.S.SparsePolynomialSizeFunction
public import P.Arithmetic.P.PolynomialTraceThroughPlaneModels

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta Polynomial
open scoped Polynomial.Bivariate

namespace RingSize2

section Division

variable {R : Type} [CommRing R] (ν : RingSize2 R)

private theorem nontrivial_of_positive_nat_degree {q : R[X]} (hd : 1 ≤ q.natDegree) : Nontrivial R := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  rw [Subsingleton.elim q 0, natDegree_zero] at hd
  omega

private theorem eq_sum_coeff_smul_x_pow (p : R[X]) :
    p = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (X : R[X]) ^ j := by
  simp only [smul_eq_C_mul]
  exact as_sum_range_C_mul_X_pow p

private theorem mod_by_monic_sum_smul_x_pow (q : R[X]) (f : ℕ → R) (s : Finset ℕ) :
    (∑ j ∈ s, f j • (X : R[X]) ^ j) %ₘ q = ∑ j ∈ s, f j • (X ^ j %ₘ q) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_modByMonic]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_modByMonic, smul_modByMonic, ih]

private theorem div_by_monic_sum_smul_x_pow (q : R[X]) (f : ℕ → R) (s : Finset ℕ) :
    (∑ j ∈ s, f j • (X : R[X]) ^ j) /ₘ q = ∑ j ∈ s, f j • (X ^ j /ₘ q) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_divByMonic]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_divByMonic, smul_divByMonic, ih]

private theorem mod_by_monic_eq_sum_coeff_smul (p q : R[X]) :
    p %ₘ q = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (X ^ j %ₘ q) := by
  conv_lhs => rw [eq_sum_coeff_smul_x_pow p]
  exact mod_by_monic_sum_smul_x_pow q _ _

private theorem div_by_monic_eq_sum_coeff_smul (p q : R[X]) :
    p /ₘ q = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (X ^ j /ₘ q) := by
  conv_lhs => rw [eq_sum_coeff_smul_x_pow p]
  exact div_by_monic_sum_smul_x_pow q _ _

private theorem x_pow_succ_div_mod_by_monic {q : R[X]} (hq : q.Monic) (hd : 1 ≤ q.natDegree) (j : ℕ) :
    X ^ (j + 1) /ₘ q = C ((X ^ j %ₘ q).coeff (q.natDegree - 1)) + X * (X ^ j /ₘ q) ∧
      X ^ (j + 1) %ₘ q = X * (X ^ j %ₘ q) - C ((X ^ j %ₘ q).coeff (q.natDegree - 1)) * q := by
  have := nontrivial_of_positive_nat_degree hd
  have hModAddDiv : X ^ j %ₘ q + q * (X ^ j /ₘ q) = X ^ j := modByMonic_add_div _ q
  have hDegEq24 : q.degree = (q.natDegree : WithBot ℕ) := degree_eq_natDegree hq.ne_zero
  have hrd : (X ^ j %ₘ q).degree < q.degree := degree_modByMonic_lt _ hq
  refine div_modByMonic_unique _ _ hq ⟨by linear_combination X * hModAddDiv, ?_⟩
  rw [hDegEq24, degree_lt_iff_coeff_zero]
  intro m hm
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [coeff_sub, coeff_X_mul, coeff_C_mul]
  rcases Nat.lt_or_ge m q.natDegree with h | h
  · have hm' : m = q.natDegree - 1 := by omega
    have h1 : m + 1 = q.natDegree := by omega
    rw [h1, hq.coeff_natDegree, hm', mul_one, sub_self]
  · rw [coeff_eq_zero_of_degree_lt (hrd.trans_le (by rw [hDegEq24]; exact_mod_cast h)),
      coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < m + 1), mul_zero, sub_zero]

private theorem x_pow_div_mod_coeff_size_bound {q : R[X]} (hq : q.Monic) (hd : 1 ≤ q.natDegree) {e : ℕ}
    (he : ∀ k, ν.size (q.coeff k) ≤ e) (j k : ℕ) :
    ν.size ((X ^ j %ₘ q).coeff k) + (e + 1) ≤ 2 ^ j * (e + 1) ∧
      ν.size ((X ^ j /ₘ q).coeff k) + (e + 1) ≤ 2 ^ j * (e + 1) := by
  have := nontrivial_of_positive_nat_degree hd
  induction j generalizing k with
  | zero =>
    have hDegEq24 : q.degree = (q.natDegree : WithBot ℕ) := degree_eq_natDegree hq.ne_zero
    have h1 : (1 : R[X]).degree < q.degree := by
      rw [degree_one, hDegEq24]
      exact_mod_cast (by omega : 0 < q.natDegree)
    obtain ⟨hBetween, hStep73⟩ := div_modByMonic_unique (f := (1 : R[X])) 0 1 hq ⟨by ring, h1⟩
    rw [pow_zero, hBetween, hStep73, coeff_one, coeff_zero]
    split_ifs <;> simp
  | succ j ih =>
    obtain ⟨hBetween, hStep73⟩ := x_pow_succ_div_mod_by_monic hq hd j
    have hA : 2 ^ (j + 1) * (e + 1) = 2 * (2 ^ j * (e + 1)) := by ring
    have hpos : e + 1 ≤ 2 ^ j * (e + 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j)
    have hc := (ih (q.natDegree - 1)).1
    rw [hBetween, hStep73, hA]
    constructor
    · rw [coeff_sub, coeff_C_mul]
      have h1 := ν.size_sub_le ((X * (X ^ j %ₘ q)).coeff k) ((X ^ j %ₘ q).coeff (q.natDegree - 1) * q.coeff k)
      have h2 := ν.bounded_mul5 ((X ^ j %ₘ q).coeff (q.natDegree - 1)) (q.coeff k)
      have h3 := he k
      have h4 : ν.size ((X * (X ^ j %ₘ q)).coeff k) + (e + 1) ≤ 2 ^ j * (e + 1) := by
        cases k with
        | zero => simpa using hpos
        | succ k => rw [coeff_X_mul]; exact (ih k).1
      generalize 2 ^ j * (e + 1) = A at *
      omega
    · cases k with
      | zero =>
        simp only [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
        generalize 2 ^ j * (e + 1) = A at *
        omega
      | succ k =>
        simp only [coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
        have h5 := (ih k).2
        generalize 2 ^ j * (e + 1) = A at *
        omega

private theorem div_mod_coeff_size_bound {p q : R[X]} (hq : q.Monic) (hd : 1 ≤ q.natDegree) {a e : ℕ}
    (ha : ∀ k, ν.size (p.coeff k) ≤ a) (he : ∀ k, ν.size (q.coeff k) ≤ e) (k : ℕ) :
    ν.size ((p %ₘ q).coeff k) ≤ (p.natDegree + 1) * (a + 2 ^ p.natDegree * (e + 1) + 1) ∧
      ν.size ((p /ₘ q).coeff k) ≤ (p.natDegree + 1) * (a + 2 ^ p.natDegree * (e + 1) + 1) := by
  have hj : ∀ j ∈ Finset.range (p.natDegree + 1), 2 ^ j * (e + 1) ≤ 2 ^ p.natDegree * (e + 1) :=
    fun j hj => Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  constructor
  · rw [mod_by_monic_eq_sum_coeff_smul, finsetSum_coeff]
    refine (ν.size_sum_le_card_mul_add_one (a := a + 2 ^ p.natDegree * (e + 1)) fun j hj' => ?_).trans (by rw [Finset.card_range])
    rw [coeff_smul, smul_eq_mul]
    have h1 := ν.bounded_mul5 (p.coeff j) ((X ^ j %ₘ q).coeff k)
    have h2 := (x_pow_div_mod_coeff_size_bound ν hq hd he j k).1
    have h3 := ha j
    have h4 := hj j hj'
    generalize 2 ^ j * (e + 1) = A at *
    generalize 2 ^ p.natDegree * (e + 1) = B at *
    omega
  · rw [div_by_monic_eq_sum_coeff_smul, finsetSum_coeff]
    refine (ν.size_sum_le_card_mul_add_one (a := a + 2 ^ p.natDegree * (e + 1)) fun j hj' => ?_).trans (by rw [Finset.card_range])
    rw [coeff_smul, smul_eq_mul]
    have h1 := ν.bounded_mul5 (p.coeff j) ((X ^ j /ₘ q).coeff k)
    have h2 := (x_pow_div_mod_coeff_size_bound ν hq hd he j k).2
    have h3 := ha j
    have h4 := hj j hj'
    generalize 2 ^ j * (e + 1) = A at *
    generalize 2 ^ p.natDegree * (e + 1) = B at *
    omega

end Division

variable {R : Type} [CommRing R] (ν : RingSize2 R) {G : ℕ → ℕ} (hG : Good G) {i b n m : ℕ} {p q : R[X]}
include hG

private theorem div_mod_coeff_size_le_iterate (hm : q.Monic) (hd : 1 ≤ q.natDegree) (hp : ν.doubleCoverPoly.size p ≤ G^[i] b)
    (hq : ν.doubleCoverPoly.size q ≤ G^[i] b) (k : ℕ) :
    ν.size ((p %ₘ q).coeff k) ≤ G^[i + 6] b ∧ ν.size ((p /ₘ q).coeff k) ≤ G^[i + 6] b := by
  have hN : p.natDegree ≤ G^[i] b := ν.natDegree_le2 hG hp
  have h1 : 1 ≤ G^[i + 1] b := le_trans (by omega) (hG.add_le_iterate (i + 1) b)
  have h2 : 2 ^ p.natDegree ≤ G^[i + 1] b := hG.two_pow_le_growth hN
  have h3 : G^[i + 1] b + 1 ≤ G^[i + 2] b := hG.val_add_le le_rfl h1
  have h4 : 2 ^ p.natDegree * (G^[i + 1] b + 1) ≤ G^[i + 3] b := hG.val_prod_le_add (hG.up h2 (by omega)) h3
  have h5 : G^[i + 1] b + 2 ^ p.natDegree * (G^[i + 1] b + 1) ≤ G^[i + 4] b :=
    hG.val_add_le (hG.up (le_refl (G^[i + 1] b)) (by omega)) h4
  have hIterLe21 : G^[i + 1] b + 2 ^ p.natDegree * (G^[i + 1] b + 1) + 1 ≤ G^[i + 5] b :=
    hG.val_add_le h5 (hG.up h1 (by omega))
  have h7 : p.natDegree + 1 ≤ G^[i + 5] b := hG.val_add_le (hG.up hN (by omega)) (hG.up h1 (by omega))
  have hB := hG.val_prod_le_add h7 hIterLe21
  have hc := div_mod_coeff_size_bound ν hm hd (fun k => ν.size_coeff_le_iterate hG hp k) (fun k => ν.size_coeff_le_iterate hG hq k) k
  exact ⟨hc.1.trans hB, hc.2.trans hB⟩

theorem mod_by_monic_size_le (hp : ν.doubleCoverPoly.size p ≤ G^[i] b) (hq : ν.doubleCoverPoly.size q ≤ G^[i] b) :
    ν.doubleCoverPoly.size (p %ₘ q) ≤ G^[i + 8] b := by
  by_cases hm : q.Monic
  · by_cases hd : 1 ≤ q.natDegree
    · refine hG.up (ν.polySize_le_of_degree_coeff_bound hG (i := i + 6) ?_
        fun k => (div_mod_coeff_size_le_iterate ν hG hm hd hp hq k).1) (by omega)
      exact hG.up ((natDegree_modByMonic_le p hm).trans (ν.natDegree_le2 hG hq)) (by omega)
    · rw [eq_one_of_monic_natDegree_zero hm (by omega), modByMonic_one]
      exact ν.doubleCoverPoly.size_zero_le_iterate hG
  · rw [modByMonic_eq_of_not_monic p hm]
    exact hG.up hp (by omega)

theorem div_by_monic_size_le (hp : ν.doubleCoverPoly.size p ≤ G^[i] b) (hq : ν.doubleCoverPoly.size q ≤ G^[i] b) :
    ν.doubleCoverPoly.size (p /ₘ q) ≤ G^[i + 8] b := by
  by_cases hm : q.Monic
  · by_cases hd : 1 ≤ q.natDegree
    · refine hG.up (ν.polySize_le_of_degree_coeff_bound hG (i := i + 6) ?_
        fun k => (div_mod_coeff_size_le_iterate ν hG hm hd hp hq k).2) (by omega)
      rw [natDegree_divByMonic p hm]
      exact hG.up ((Nat.sub_le _ _).trans (ν.natDegree_le2 hG hp)) (by omega)
    · rw [eq_one_of_monic_natDegree_zero hm (by omega), divByMonic_one]
      exact hG.up hp (by omega)
  · rw [divByMonic_eq_of_not_monic p hm]
    exact ν.doubleCoverPoly.size_zero_le_iterate hG

theorem univariate_division_value_size_le (hn : n ≤ G^[i] b) (hq : ν.doubleCoverPoly.size q ≤ G^[i] b) (hp : ν.doubleCoverPoly.size p ≤ G^[i] b) :
    ν.size (polynomialTrace n q p) ≤ G^[i + 13] b := by
  unfold polynomialTrace
  refine hG.up (ν.val_sum_le_log_card hG (i := i + 12) ?_ fun j hj => ?_) (by omega)
  · rw [Finset.card_range]
    exact hG.up hn (by omega)
  · have hj' : j ≤ G^[i + 1] b := hG.up ((Finset.mem_range.mp hj).le.trans hn) (by omega)
    have hX : ν.doubleCoverPoly.size ((X : R[X]) ^ j) ≤ G^[i + 2] b := ν.doubleCoverPoly.twice_pow_le hG (ν.polySize_X_le_iterate hG (i := i)) hj'
    have hpX : ν.doubleCoverPoly.size (p * X ^ j) ≤ G^[i + 3] b := ν.doubleCoverPoly.val_prod_le_add hG (hG.up hp (by omega)) hX
    have hStep73 := ν.mod_by_monic_size_le hG hpX (hG.up hq (by omega))
    exact hG.up (ν.size_coeff_le_iterate hG hStep73 j) (by omega)

theorem bivariate_division_value_size_le {E P : R[X][Y]} (hn : n ≤ G^[i] b) (hm : m ≤ G^[i] b) (hE : ν.bivariatePolySize.size E ≤ G^[i] b)
    (hq : ν.doubleCoverPoly.size q ≤ G^[i] b) (hP : ν.bivariatePolySize.size P ≤ G^[i] b) :
    ν.doubleCoverPoly.size (iteratedPolynomialTrace n m E q P) ≤ G^[i + 26] b := by
  unfold iteratedPolynomialTrace
  have h1 : ν.doubleCoverPoly.size (polynomialTrace n E P) ≤ G^[i + 13] b := ν.doubleCoverPoly.univariate_division_value_size_le hG hn hE hP
  have h2 := ν.bivariateSize_map_C_le hG h1
  have h3 : ν.bivariatePolySize.size (q.map C) ≤ G^[i + 1] b := ν.bivariateSize_map_C_le hG (hG.up hq (by omega))
  have h4 : ν.bivariatePolySize.size (C (X : R[X])) ≤ G^[i + 1] b := ν.doubleCoverPoly.polySize_C_le_iterate hG (ν.polySize_X_le_iterate hG (i := i) (b := b))
  have h5 := ν.bivariatePolySize.scheme_sub_le_sum_pair hG h3 h4
  have hIterLe21 := ν.doubleCoverPoly.univariate_division_value_size_le hG (hG.up hm (by omega : i ≤ i + 13)) (hG.up h5 (by omega)) h2
  exact hG.up hIterLe21 (by omega)

end RingSize2

end ArithmeticCore.FrobeniusProjectiveFiltration
