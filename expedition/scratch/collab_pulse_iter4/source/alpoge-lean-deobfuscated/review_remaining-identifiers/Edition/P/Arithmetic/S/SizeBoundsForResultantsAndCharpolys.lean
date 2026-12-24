/- Reading edition
Bounds sizes of Sylvester entries, resultants, Bezout cofactors, characteristic
polynomials, derivative resultants, critical value polynomials and iterated critical data
through iterates of a growth function.
-/

module
public import P.Arithmetic.P.PolynomialDivisionSizeBounds
public import P.Arithmetic.P.PlaneChartsAndHomogeneousEvaluation

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta Polynomial
open scoped Polynomial.Bivariate

namespace RingSize2

section Level
variable {R : Type} [CommRing R] (ν : RingSize2 R) {G : ℕ → ℕ} (hG : Good G) {i b n m : ℕ} {p q : R[X]}
include hG

private theorem sylvester_entry_size_le (hp : ν.doubleCoverPoly.size p ≤ G^[i] b) (hq : ν.doubleCoverPoly.size q ≤ G^[i] b)
    (k l : Fin (m + n)) : ν.size (sylvester p q m n k l) ≤ G^[i + 1] b := by
  induction l using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    exact ν.size_ite_le hG (ν.size_coeff_le_iterate hG hq _) (ν.size_zero_le_iterate hG)
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    exact ν.size_ite_le hG (ν.size_coeff_le_iterate hG hp _) (ν.size_zero_le_iterate hG)

private theorem degreeLT_size_le {N j : ℕ} (f : R[X]_N) (hN : N ≤ G^[j] b)
    (hf : ∀ k, ν.size ((degreeLT.basis R N).repr f k) ≤ G^[j] b) : ν.doubleCoverPoly.size (f : R[X]) ≤ G^[j + 1] b := by
  have hfDeg : (f : R[X]).degree < N := mem_degreeLT.1 f.2
  refine ν.polySize_le_of_degree_coeff_bound hG ?_ fun k => ?_
  · exact (natDegree_le_of_degree_le hfDeg.le).trans hN
  · by_cases hk : k < N
    · simpa using hf ⟨k, hk⟩
    · rw [coeff_eq_zero_of_degree_lt (hfDeg.trans_le (by exact_mod_cast not_lt.1 hk))]
      exact ν.size_zero_le_iterate hG

theorem resultant_size_le2 (hp : ν.doubleCoverPoly.size p ≤ G^[i] b) (hq : ν.doubleCoverPoly.size q ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (hn : n ≤ G^[i] b) : ν.size (resultant p q m n) ≤ G^[i + 5] b := by
  have h := ν.size_det_le_iterate hG (hG.natCard_fin_le_iterate (hG.val_add_le hm hn)) (ν.sylvester_entry_size_le hG hp hq)
  exact hG.up h (by omega)

theorem exists_bezout_size_le (hp : ν.doubleCoverPoly.size p ≤ G^[i] b) (hq : ν.doubleCoverPoly.size q ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (hn : n ≤ G^[i] b) (hpDegLe : p.natDegree ≤ m) (hqDegLe : q.natDegree ≤ n) (h : m ≠ 0 ∨ n ≠ 0) :
    ∃ u v : R[X], u.degree < n ∧ v.degree < m ∧ p * u + q * v = C (resultant p q m n) ∧
      ν.doubleCoverPoly.size u ≤ G^[i + 9] b ∧ ν.doubleCoverPoly.size v ≤ G^[i + 9] b := by
  have h1 : (1 : R[X]) ∈ degreeLT R (m + n) := by
    rw [mem_degreeLT]
    refine degree_one_le.trans_lt ?_
    exact_mod_cast Nat.pos_of_ne_zero (by omega)
  set w := adjSylvester (m := m) (n := n) p q ⟨1, h1⟩ with hw
  have heq : ((sylvesterMap p q hpDegLe hqDegLe w)).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester p q hpDegLe hqDegLe) ⟨1, h1⟩).1)
  have hsum : p * (w.2 : R[X]) + q * (w.1 : R[X]) = C (resultant p q m n) := by
    simpa [Algebra.smul_def] using heq
  have hcard : Nat.card (Fin (m + n)) ≤ G^[i + 4] b :=
    hG.natCard_fin_le_iterate (hG.up (hG.val_add_le hm hn) (by omega))
  have hrep : ∀ j, ν.size ((((degreeLT.basis R m).prod (degreeLT.basis R n)).reindex finSumFinEquiv).repr w j)
      ≤ G^[i + 6] b := by
    intro j
    rw [hw, adjSylvester, Matrix.repr_toLin]
    refine ν.size_mulVec_le hG hcard (fun k l => ?_) (fun l => ?_) j
    · exact ν.size_adjugate_entry_le_iterate hG (hG.natCard_fin_le_iterate (hG.val_add_le hm hn)) (ν.sylvester_entry_size_le hG hp hq) k l
    · rw [degreeLT.basis_repr, coeff_one]
      exact ν.size_ite_le hG (ν.one_le_bound3 hG) (ν.size_zero_le_iterate hG)
  refine ⟨w.2, w.1, mem_degreeLT.1 w.2.2, mem_degreeLT.1 w.1.2, hsum, ?_, ?_⟩
  · refine hG.up (ν.degreeLT_size_le hG w.2 (hG.up (j := i + 6) hn (by omega)) fun k => ?_) (by omega)
    have := hrep (finSumFinEquiv (Sum.inr k))
    rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inr] at this
  · refine hG.up (ν.degreeLT_size_le hG w.1 (hG.up (j := i + 6) hm (by omega)) fun k => ?_) (by omega)
    have := hrep (finSumFinEquiv (Sum.inl k))
    rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inl] at this

theorem charpoly_size_le {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) : ν.doubleCoverPoly.size M.charpoly ≤ G^[i + 6] b := by
  have hSizeLe31 : ∀ k l, ν.doubleCoverPoly.size (M.charmatrix k l) ≤ G^[i + 2] b := by
    intro k l
    rw [Matrix.charmatrix_apply]
    refine ν.doubleCoverPoly.scheme_sub_le_sum_pair hG ?_ (hG.up (ν.polySize_C_le_iterate hG (hM k l)) (by omega))
    rw [Matrix.diagonal_apply]
    exact ν.doubleCoverPoly.size_ite_le hG (ν.polySize_X_le_iterate hG) (ν.doubleCoverPoly.size_zero_le_iterate hG)
  exact hG.up (ν.doubleCoverPoly.size_det_le_iterate hG (hG.up hα (by omega)) hSizeLe31) (by omega)

theorem derivativeResultant_size_le {E : R[X][Y]} (hn : n ≤ G^[i] b) (hE : ν.bivariatePolySize.size E ≤ G^[i] b) :
    ν.doubleCoverPoly.size (derivativeResultant2 n E) ≤ G^[i + 9] b := by
  have hd : ν.doubleCoverPoly.doubleCoverPoly.size (derivative E) ≤ G^[i + 4] b := ν.doubleCoverPoly.size_derivative_le_iterate hG hE
  have h := ν.doubleCoverPoly.resultant_size_le2 hG (hG.up hE (by omega)) hd (hG.up hn (by omega))
    (hG.scheme_sub_le_sum_pair (y := 1) (hG.up hn (by omega)))
  simpa [derivativeResultant2] using h

theorem criticalValueCharPoly_size_le [Algebra ℚ R] (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) (hn : n ≤ G^[i] b)
    (hp : ν.doubleCoverPoly.size p ≤ G^[i] b) : ν.doubleCoverPoly.size (criticalValueCharPoly n p) ≤ G^[i + 22] b := by
  have hc : ν.size (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) ≤ G^[i + 1] b := by
    have := hν (n + 1)
    push_cast at this
    exact this.trans (hG.add_one_le_iterate_succ hn)
  have hSizeBound : ν.doubleCoverPoly.size (C (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) * derivative p) ≤ G^[i + 5] b :=
    ν.doubleCoverPoly.val_prod_le_add hG (hG.up (ν.polySize_C_le_iterate hG hc) (by omega)) (ν.size_derivative_le_iterate hG hp)
  have hSizeLe31 : ∀ k l : Fin n, ν.size (((p * X ^ (l : ℕ)) %ₘ
      (C (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) * derivative p)).coeff k) ≤ G^[i + 14] b := by
    intro k l
    have hX : ν.doubleCoverPoly.size ((X : R[X]) ^ (l : ℕ)) ≤ G^[i + 2] b :=
      ν.doubleCoverPoly.twice_pow_le hG (ν.polySize_X_le_iterate hG) (hG.up (l.2.le.trans hn) (by omega))
    have hmul : ν.doubleCoverPoly.size (p * X ^ (l : ℕ)) ≤ G^[i + 3] b :=
      ν.doubleCoverPoly.val_prod_le_add hG (hG.up hp (by omega)) hX
    exact ν.size_coeff_le_iterate hG (ν.mod_by_monic_size_le hG (hG.up hmul (by omega)) hSizeBound) k
  have h := ν.charpoly_size_le hG (hG.natCard_fin_le_iterate (hG.up hn (by omega))) hSizeLe31
  exact hG.up h (by omega)

end Level

private theorem iteratedCritical_size_le_aux {R : Type} [CommRing R] [Algebra ℚ R] (ν : RingSize2 R) {G : ℕ → ℕ} (hG : Good G)
    (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) (r : ℕ) :
    ∀ (i b : ℕ) (p : R[X]), r ≤ G^[i] b → ν.doubleCoverPoly.size p ≤ G^[i] b →
      ν.doubleCoverPoly.size (iteratedCriticalPolynomial r p) ≤ G^[26 * r + i + 1] b ∧
        ∀ a, ν.size (iteratedCriticalValues r p a) ≤ G^[26 * r + i + 1] b := by
  induction r with
  | zero =>
    intro i b p _ _
    refine ⟨?_, fun a => a.elim0⟩
    simpa [iteratedCriticalPolynomial] using ν.polySize_X_le_iterate hG (i := i) (b := b)
  | succ r ih =>
    intro i b p hr hp
    have hs := ν.criticalValueCharPoly_size_le hG hν ((Nat.le_succ r).trans hr) hp
    obtain ⟨h₁, h₂⟩ := ih (i + 22) b (criticalValueCharPoly r p) (hG.up ((Nat.le_succ r).trans hr) (by omega)) hs
    have hIndexArith : 26 * r + (i + 22) + 1 ≤ 26 * (r + 1) + i + 1 - 4 := by omega
    have hp' : ν.doubleCoverPoly.size p ≤ G^[26 * (r + 1) + i + 1 - 4] b := hG.up hp (by omega)
    have h₁' := hG.up h₁ hIndexArith
    refine ⟨?_, fun a => ?_⟩
    · have := ν.bounded_comp hG h₁' hp'
      simp only [iteratedCriticalPolynomial]
      exact hG.up this (by omega)
    · refine Fin.cases ?_ (fun a => ?_) a
      · have := ν.size_eval_le_iterate hG h₁' (ν.size_zero_le_iterate hG)
        simp only [iteratedCriticalValues, Fin.cons_zero]
        exact hG.up this (by omega)
      · simp only [iteratedCriticalValues, Fin.cons_succ]
        exact hG.up (h₂ a) (by omega)

theorem iteratedCritical_size_le_jump {R : Type} [CommRing R] [Algebra ℚ R] (ν : RingSize2 R) {G : ℕ → ℕ} (hG : Good G)
    (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) {b r : ℕ} {p : R[X]} (hr : r ≤ b)
    (hp : ν.doubleCoverPoly.size p ≤ b) :
    ν.doubleCoverPoly.size (iteratedCriticalPolynomial r p) ≤ jump2 G b ∧ ∀ a, ν.size (iteratedCriticalValues r p a) ≤ jump2 G b := by
  obtain ⟨h₁, h₂⟩ := iteratedCritical_size_le_aux ν hG hν r 0 b p hr hp
  have hle : 26 * r + 0 + 1 ≤ G^[99] b :=
    hG.up (hG.add_one_le_iterate_succ (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := 0) (x := 26) (by norm_num)) (hG.of_le2 2 hr))) (by norm_num)
  exact ⟨h₁.trans (hG.iterate_le_jump hle), fun a => (h₂ a).trans (hG.iterate_le_jump hle)⟩

end RingSize2

end ArithmeticCore.FrobeniusProjectiveFiltration
