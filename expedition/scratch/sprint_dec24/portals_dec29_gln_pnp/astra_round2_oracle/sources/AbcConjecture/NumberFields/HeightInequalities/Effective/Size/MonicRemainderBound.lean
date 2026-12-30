module
public import AbcConjecture.NumberFields.HeightInequalities.Effective.Size.RelationsStatement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Size

section Sizes
open MvPolynomial

private def coeffSum {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeffSum_eq_of_subset {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : coeffSum P = ∑ a ∈ S, (P.coeff a).natAbs := by
  unfold coeffSum
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [MvPolynomial.notMem_support_iff.mp ha]

private theorem coeffSum_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffSum (P + Q) ≤ coeffSum P + coeffSum Q := by
  classical
  rw [coeffSum_eq_of_subset (P + Q) (S := P.support ∪ Q.support) support_add,
    coeffSum_eq_of_subset P Finset.subset_union_left, coeffSum_eq_of_subset Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem coeffSum_neg {σ : Type} (P : MvPolynomial σ ℤ) : coeffSum (-P) = coeffSum P := by
  simp [coeffSum, support_neg]

private theorem coeffSum_monomial {σ : Type} (s : σ →₀ ℕ) (c : ℤ) : coeffSum (monomial s c) = c.natAbs := by
  classical
  rw [coeffSum_eq_of_subset _ (S := {s}) support_monomial_subset]
  simp

private theorem coeffSum_mul_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffSum (P * Q) ≤ coeffSum P * coeffSum Q := by
  have hz : coeffSum (0 : MvPolynomial σ ℤ) = 0 := by simp [coeffSum]
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (Finset.le_sum_of_subadditive coeffSum hz.le coeffSum_add_le _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => Finset.le_sum_of_subadditive coeffSum hz.le coeffSum_add_le _ _).trans ?_
  simp only [monomial_mul_monomial, coeffSum_monomial, Int.natAbs_mul]
  rw [coeffSum, coeffSum, Finset.sum_mul_sum]

private theorem bounded_zero {σ : Type} (b : ℕ) : Bounded b (0 : MvPolynomial σ ℤ) := by
  simp [Bounded]

private theorem bounded_sub_mul {σ : Type} {b g : ℕ} {P c w : MvPolynomial σ ℤ} (hP : Bounded b P)
    (hc : Bounded b c) (hw : Bounded g w) : Bounded (b + g + 1) (P - c * w) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (by have := hP.1; omega) ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (by have := hc.1; have := hw.1; omega)
  · have h1 : coeffSum (P - c * w) ≤ coeffSum P + coeffSum c * coeffSum w := by
      rw [sub_eq_add_neg]
      exact (coeffSum_add_le _ _).trans (by rw [coeffSum_neg]; exact Nat.add_le_add_left (coeffSum_mul_le _ _) _)
    have h2 : coeffSum c * coeffSum w ≤ 2 ^ b * 2 ^ g := Nat.mul_le_mul hc.2 hw.2
    have h3 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    have h4 : 2 ^ b ≤ 2 ^ b * 2 ^ g := Nat.le_mul_of_pos_right _ h3
    have h5 : coeffSum P ≤ 2 ^ b := hP.2
    show coeffSum (P - c * w) ≤ 2 ^ (b + g + 1)
    rw [pow_succ, pow_add]
    linarith

end Sizes

open Polynomial

private theorem pow_succ_modByMonic {σ : Type} {W : Polynomial (MvPolynomial σ ℤ)} (hW : W.Monic)
    (hd : 1 ≤ W.natDegree) (k : ℕ) :
    X ^ (k + 1) %ₘ W = X * (X ^ k %ₘ W) - C ((X ^ k %ₘ W).coeff (W.natDegree - 1)) * W := by
  set r := X ^ k %ₘ W with hr
  set c := r.coeff (W.natDegree - 1)
  have hW0 : W ≠ 0 := hW.ne_zero
  have hrd : r.degree < W.natDegree := by
    rw [← degree_eq_natDegree hW0]; exact degree_modByMonic_lt _ hW
  have hdeg : (X * r - C c * W).degree < W.degree := by
    rw [degree_eq_natDegree hW0, degree_lt_iff_coeff_zero]
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [coeff_sub, coeff_X_mul, coeff_C_mul]
    rcases hm.lt_or_eq with hlt | heq
    · rw [coeff_eq_zero_of_degree_lt (hrd.trans_le (by exact_mod_cast (by omega : W.natDegree ≤ m))),
        coeff_eq_zero_of_natDegree_lt hlt]
      simp
    · have h1 : m = W.natDegree - 1 := by omega
      rw [← heq, ← Polynomial.leadingCoeff, hW.leadingCoeff, h1]
      simp [c]
  rw [← (modByMonic_eq_self_iff hW).mpr hdeg]
  refine modByMonic_eq_of_dvd_sub hW ⟨X * (X ^ k /ₘ W) + C c, ?_⟩
  have h := modByMonic_add_div (X ^ k) W
  rw [← hr] at h
  linear_combination (-X) * h

theorem modByMonicBound : ModByMonicBound := by
  intro σ g k W hW hWb
  by_cases hW1 : W = 1
  · subst hW1
    intro j
    simpa [modByMonic_one] using bounded_zero _
  have hd : 1 ≤ W.natDegree := by
    by_contra h
    exact hW1 (hW.natDegree_eq_zero.mp (by omega))
  induction k with
  | zero =>
    intro j
    have h1 : (1 : Polynomial (MvPolynomial σ ℤ)) %ₘ W = 1 := by
      rw [modByMonic_eq_self_iff hW, degree_one, degree_eq_natDegree hW.ne_zero]
      exact_mod_cast (by omega : 0 < W.natDegree)
    rw [pow_zero, h1, coeff_one]
    split_ifs
    · simp [Bounded]
    · exact bounded_zero _
  | succ k ih =>
    intro j
    rw [pow_succ_modByMonic hW hd, coeff_sub, coeff_C_mul]
    have hb : (g + 1) * (k + 1) = (g + 1) * k + g + 1 := by ring
    rw [hb]
    refine bounded_sub_mul ?_ (ih _) (hWb j)
    rcases j with _ | j
    · rw [coeff_X_mul_zero]; exact bounded_zero _
    · rw [coeff_X_mul]; exact ih j

end AbcNumberFields.V.EffectiveHeightInequalities.Size
