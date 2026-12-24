/- Reading edition
Counts bounded integer polynomials, constructs a polynomial vanishing on exceptional
tuples, and applies a quotient minor estimate to obtain a normalized height bound.
-/

import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.AdditionalResults.G.GenericPointPolynomialVanishing
import P.AdditionalResults.N.NormalizedHeightBoundTransfer

set_option autoImplicit false

noncomputable section
namespace DynamicalHeightBounds
open TwoEmbeddingInterpolation TwoEmbeddingInterpolation.SchemeSetting2 NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.PointBounds2
open ArithmeticCore.V.Vojta (Bounded2 Exceptional2 tangentLogMinor polynomial_bound_properties2)

theorem card_bounded_polynomials_le3 (m e : ℕ) : (finite_bounded_polynomials3 (Fin m) e).toFinset.card ≤ (2 ^ (e + 2)) ^ (e + 1) ^ m := by
  classical
  let mon : (Fin m → Fin (e + 1)) → Fin m →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have hSupportMon : ∀ H : MvPolynomial (Fin m) ℤ, Bounded2 e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩, Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial (Fin m) ℤ, Bounded2 e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e := fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin m → Fin (e + 1) =>
    Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H v => H.coeff (mon v)) (fun H hH => ?_) (fun H hH H' hHOther h => ?_)).trans ?_
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun v => Finset.mem_Icc.2 ?_)
    have := hcoeff H (by simpa using hH) (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := hSupportMon H (by simpa using hH) a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := hSupportMon H' (by simpa using hHOther) a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']
  · rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    refine Nat.pow_le_pow_left (Int.toNat_le.2 ?_) _
    have : (0 : ℤ) < 2 ^ e := by positivity
    push_cast
    rw [pow_add]
    linarith

theorem exists_annihilating_polynomial (m e : ℕ) : ∃ H : MvPolynomial (Fin m) ℤ, H ≠ 0 ∧
    H.totalDegree ≤ (2 ^ (e + 2)) ^ (e + 1) ^ m * e ∧
    ∀ (F : Type) [Field F] (x : Fin m → F), Exceptional2 e x → aeval x H = 0 := by
  classical
  refine ⟨∏ H ∈ (finite_bounded_polynomials3 (Fin m) e).toFinset.erase 0, H,
    Finset.prod_ne_zero_iff.2 fun H hH => Finset.ne_of_mem_erase hH, ?_, ?_⟩
  · refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ e fun H hH =>
      ((Set.Finite.mem_toFinset _).1 (Finset.mem_of_mem_erase hH)).1).trans ?_)
    exact Nat.mul_le_mul_right _ (Finset.card_erase_le.trans (card_bounded_polynomials_le3 m e))
  · rintro F _ x ⟨H, h0, hb, hx⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h0, (Set.Finite.mem_toFinset _).2 hb⟩) hx

theorem normalized_coordinate_bounded_one (m : ℕ) (j : Fin (m + 3)) : Bounded2 1 (trivialAbelianVariety m j) := by
  obtain ⟨-, h0, hX, hC, -⟩ := polynomial_bound_properties2 (Fin m ⊕ Empty) Empty 1 1 0 0
  induction j using fin_add_three_cases with
  | h0 => exact h0
  | h1 => exact h0
  | h2 => exact hC 1 (by norm_num)
  | h k => exact hX _

theorem normalized_bound_of_quotient_minor {E : ℕ → ℕ} (hQ : QuotientMinorHeightBound E) {m g : ℕ} (hm : 1 ≤ m) (hg₀ : g = m * (m + 4)) :
    NormalizedDifferenceHeightBound2 m ((2 ^ (E g + 2)) ^ (E g + 1) ^ m * E g) (E g) := by
  have hcard : Fintype.card (Fin m ⊕ Empty) + Fintype.card (Fin m × Fin (m + 3)) ≤ g := by
    rw [hg₀, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_empty]
    exact le_of_eq (by ring)
  have hg : 2 * m ≤ g := by nlinarith
  have hb : ∀ q : Fin m × Fin (m + 3), Bounded2 g (trivialAbelianVariety m (shiftByThree q.1) - trivialAbelianVariety m q.2) := fun q => by
    rw [sub_eq_add_neg]
    exact (polynomial_bound_properties2 _ Empty 2 g _ 0).1 (by omega) ((polynomial_bound_properties2 _ Empty 1 1 _ _).2.2.2.2.2.1 (normalized_coordinate_bounded_one m _)
      ((polynomial_bound_properties2 _ Empty 1 1 _ 0).2.2.2.2.1 (normalized_coordinate_bounded_one m _)))
  have hb1 : Bounded2 g (1 : MvPolynomial (Fin m ⊕ Empty) ℤ) :=
    (polynomial_bound_properties2 _ Empty 1 g _ 0).1 (by omega) (normalized_coordinate_bounded_one m 2)
  obtain ⟨H, hHNonneg, hd, hH⟩ := exists_annihilating_polynomial m (E g)
  refine ⟨H, hHNonneg, hd, fun F _ _ z z0 hTraceBound hTopGram hz a b ha hb' => ?_⟩
  have hEvalEq : ∀ j, aeval (Sum.elim (fun k => z (shiftByThree k)) fun e : Empty => e.elim) (trivialAbelianVariety m j) = z j := fun j => by
    induction j using fin_add_three_cases with
    | h0 => rw [z0, index_zero, map_zero]
    | h1 => rw [hTraceBound, genericPoint_one, map_zero]
    | h2 => rw [hTopGram, genericPoint_two, map_one]
    | h k => rw [genericPoint_shift, aeval_X, Sum.elim_inl]
  have hQ' := hQ g (Fin m) Empty (Fin m × Fin (m + 3)) (fun e => e.elim)
    (fun q => trivialAbelianVariety m (shiftByThree q.1) - trivialAbelianVariety m q.2) (fun _ => 1) hcard (fun e => e.elim) (fun q => ⟨hb q, hb1⟩)
    F (Sum.elim (fun k => z (shiftByThree k)) fun e => e.elim)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim) (fun q => z (shiftByThree q.1) - z q.2) (TwoEmbeddingInterpolation.SchemeSetting2.residueRatio F)
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun q => by simp [hEvalEq])
    (fun s q => by simp [TwoEmbeddingInterpolation.SchemeSetting2.residueRatio, Fintype.sum_sum_type, pderiv_genericPoint, apply_ite (aeval _)])
  have hJacA := fun v => jacobian_det_eq_inv_prod (fun q => z (shiftByThree q.1) - z q.2) (a v) fun k => (ha v k).1
  have hJacB := fun w => jacobian_det_eq_inv_prod (fun q => z (shiftByThree q.1) - z q.2) (b w) fun k => (hb' w k).1
  have h := hQ'.resolve_left (fun h => hz (hH F _ h)) (fun v k => (k, a v k)) (fun w k => (k, b w k))
    (fun v => by rw [hJacA]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (ha v k).2))
    (fun w => by rw [hJacB]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (hb' w k).2))
  simp only [placeLogSum, hJacA, hJacB, Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero] at h
  have hε : 1 / ((g : ℝ) + 1) ≤ 1 / (2 * m + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hg)
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add
    (mul_le_mul_of_nonneg_right hε (Finset.sum_nonneg fun k _ => zero_le_logHeight₁ _)) le_rfl))
  rw [truncatedDistanceSum]
  congr!

end DynamicalHeightBounds
