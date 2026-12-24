/- Reading edition
Identifies bounded-degree monomials with homogeneous exponents and multisets to count them
by binomial coefficients, then proves binomial comparisons giving doubling and
three-quarters ratio bounds.
-/

import P.AdditionalResults.G.GenericPointsAndFormMonomials
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupportingContext.HeightAndValuationLemmas.GenericEvaluationAux
open MvPolynomial Module BoundContext SupplementaryConditions
noncomputable section

variable {N : ℕ}

theorem degree_cons2 (y : ℕ) (s : Fin N →₀ ℕ) : (Finsupp.cons y s).degree = y + s.degree := by
  simp only [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.cons_zero, Finsupp.cons_succ]

def boundedToHomogeneousEquiv (N k : ℕ) : BoundedMultiIndex N k ≃ {d : Fin (N + 1) →₀ ℕ | d.degree = k} where
  toFun α := ⟨Finsupp.cons (k - α.1.degree) α.1, by
    have h : α.1.degree ≤ k := α.2
    show (Finsupp.cons (k - α.1.degree) α.1).degree = k
    rw [degree_cons2]; omega⟩
  invFun d := ⟨Finsupp.tail d.1, by
    have h : d.1.degree = k := d.2
    have e := degree_cons2 (d.1 0) (Finsupp.tail d.1)
    rw [Finsupp.cons_tail] at e
    show (Finsupp.tail d.1).degree ≤ k
    omega⟩
  left_inv α := by
    apply Subtype.ext
    exact Finsupp.tail_cons ..
  right_inv d := by
    have h : d.1.degree = k := d.2
    have e := degree_cons2 (d.1 0) (Finsupp.tail d.1)
    rw [Finsupp.cons_tail] at e
    apply Subtype.ext
    show Finsupp.cons (k - (Finsupp.tail d.1).degree) (Finsupp.tail d.1) = d.1
    rw [show k - (Finsupp.tail d.1).degree = d.1 0 by omega]
    exact Finsupp.cons_tail ..

def homogeneousExponentsEquivSym (N k : ℕ) : {d : Fin (N + 1) →₀ ℕ | d.degree = k} ≃ Sym (Fin (N + 1)) k where
  toFun d := ⟨Finsupp.toMultiset d.1, by
    have h : d.1.degree = k := d.2
    have e : (d.1.sum fun _ => id) = d.1.degree := by rw [Finsupp.degree_apply]; rfl
    rw [Finsupp.card_toMultiset, e]
    exact h⟩
  invFun s := ⟨Multiset.toFinsupp s.1, by
    have h := Finsupp.card_toMultiset (Multiset.toFinsupp s.1)
    rw [Multiset.toFinsupp_toMultiset] at h
    show (Multiset.toFinsupp s.1).degree = k
    rw [Finsupp.degree_apply]
    exact h.symm.trans s.2⟩
  left_inv d := by
    apply Subtype.ext
    exact Finsupp.toMultiset_toFinsupp ..
  right_inv s := by
    apply Subtype.ext
    exact Multiset.toFinsupp_toMultiset ..

theorem two_mul_card_monomials (k : ℕ) : Fintype.card (BoundedMultiIndex N k) = (k + N).choose N := by
  rw [Fintype.card_congr ((boundedToHomogeneousEquiv N k).trans (homogeneousExponentsEquivSym N k)), Sym.card_sym_eq_multichoose, Nat.multichoose_eq,
    Fintype.card_fin, show N + 1 + k - 1 = k + N by omega]
  exact Nat.choose_symm_add

theorem card_monomials_mono {k k' : ℕ} (h : k ≤ k') : Fintype.card (BoundedMultiIndex N k) ≤ Fintype.card (BoundedMultiIndex N k') := by
  rw [two_mul_card_monomials, two_mul_card_monomials]
  exact Nat.choose_le_choose N (by omega)

theorem succ_mul_choose_eq_choose_succ_mul_succ : ∀ n k : ℕ, (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1)
  | 0, 0 => by simp
  | 0, k + 1 => by
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 + 1 < k + 1 + 1)]
    simp
  | n + 1, 0 => by simp [Nat.choose_one_right]
  | n + 1, k + 1 => by
    have h1 := succ_mul_choose_eq_choose_succ_mul_succ n k
    have h2 := succ_mul_choose_eq_choose_succ_mul_succ n (k + 1)
    have hp := Nat.choose_succ_succ n k
    have hq := Nat.choose_succ_succ (n + 1) (k + 1)
    rw [hq]
    nlinarith [h1, h2, hp]

theorem choose_le_two_pow_mul_choose (m m' : ℕ) (h : m ≤ 2 * m') : ∀ N : ℕ, (m + N).choose N ≤ 2 ^ N * (m' + N).choose N
  | 0 => by simp
  | N + 1 => by
    have ih := choose_le_two_pow_mul_choose m m' h N
    have e1 := succ_mul_choose_eq_choose_succ_mul_succ (m + N) N
    have e2 := succ_mul_choose_eq_choose_succ_mul_succ (m' + N) N
    rw [← add_assoc, ← add_assoc]
    have key : (m + N + 1).choose (N + 1) * (N + 1) ≤ 2 ^ (N + 1) * (m' + N + 1).choose (N + 1) * (N + 1) := by
      rw [← e1, mul_assoc, ← e2]
      calc (m + N + 1) * (m + N).choose N ≤ (2 * (m' + N + 1)) * (2 ^ N * (m' + N).choose N) :=
            Nat.mul_le_mul (by omega) ih
        _ = 2 ^ (N + 1) * ((m' + N + 1) * (m' + N).choose N) := by ring
    exact Nat.le_of_mul_le_mul_right key (Nat.succ_pos N)

theorem card_monomials_double_le (n b : ℕ) : Fintype.card (BoundedMultiIndex N (8 * n + b)) ≤ 2 ^ N * Fintype.card (BoundedMultiIndex N (4 * n + b)) := by
  rw [two_mul_card_monomials, two_mul_card_monomials]
  exact choose_le_two_pow_mul_choose _ _ (by omega) N

theorem four_mul_choose_le_three_mul_choose (m m' : ℕ) (hm : m ≤ m') (h1 : 4 * (m + 1) ≤ 3 * (m' + 1)) :
    ∀ N : ℕ, 4 * (m + (N + 1)).choose (N + 1) ≤ 3 * (m' + (N + 1)).choose (N + 1)
  | 0 => by simpa using h1
  | N + 1 => by
    have ih := four_mul_choose_le_three_mul_choose m m' hm h1 N
    have e1 := succ_mul_choose_eq_choose_succ_mul_succ (m + (N + 1)) (N + 1)
    have e2 := succ_mul_choose_eq_choose_succ_mul_succ (m' + (N + 1)) (N + 1)
    rw [show m + (N + 1 + 1) = m + (N + 1) + 1 by omega, show m' + (N + 1 + 1) = m' + (N + 1) + 1 by omega]
    have key : 4 * (m + (N + 1) + 1).choose (N + 1 + 1) * (N + 1 + 1) ≤
        3 * (m' + (N + 1) + 1).choose (N + 1 + 1) * (N + 1 + 1) := by
      rw [mul_assoc, ← e1, mul_assoc, ← e2]
      calc 4 * ((m + (N + 1) + 1) * (m + (N + 1)).choose (N + 1))
          = (m + (N + 1) + 1) * (4 * (m + (N + 1)).choose (N + 1)) := by ring
        _ ≤ (m' + (N + 1) + 1) * (3 * (m' + (N + 1)).choose (N + 1)) := Nat.mul_le_mul (by omega) ih
        _ = 3 * ((m' + (N + 1) + 1) * (m' + (N + 1)).choose (N + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right key (Nat.succ_pos _)

theorem card_monomials_ratio_le (hN : 1 ≤ N) {n b : ℕ} (hb : b + 2 ≤ n) :
    4 * Fintype.card (BoundedMultiIndex N (2 * n + b)) ≤ 3 * Fintype.card (BoundedMultiIndex N (4 * n + b)) := by
  rw [two_mul_card_monomials, two_mul_card_monomials]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  exact four_mul_choose_le_three_mul_choose _ _ (by omega) (by omega) M

end
end SupportingContext.HeightAndValuationLemmas.GenericEvaluationAux
