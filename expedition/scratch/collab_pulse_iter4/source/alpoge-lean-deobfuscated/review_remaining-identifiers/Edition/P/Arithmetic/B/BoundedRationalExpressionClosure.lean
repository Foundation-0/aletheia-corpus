/- Reading edition
Shows that elements expressible as bounded-height rational functions of a pair are closed
under polynomial sums, polynomial evaluation, bivariate evaluation and composition, with
iterated bound growth.
-/

module
public import P.Arithmetic.B.BoundedRationalExpressionArithmetic

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta NumberField Polynomial
open scoped Polynomial.Bivariate

namespace HasBoundedRationalExpression2

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} {u v w : K}
include hG

private theorem finset_sum_mul_pow {d : ℕ} {a : ℕ → K} (hd : d ≤ G^[i] b)
    (ha : ∀ j, HasBoundedRationalExpression2 F J x y (G^[i] b) (a j)) (hWitness : HasBoundedRationalExpression2 F J x y (G^[i] b) v) :
    HasBoundedRationalExpression2 F J x y (G^[i + 3] b) (∑ j ∈ Finset.range (d + 1), a j * v ^ j) := by
  have hcard : (Finset.range (d + 1)).card ≤ G^[i + 2] b := by
    rw [Finset.card_range]
    have h₁ := hG.add_le_iterate 1 (G^[i] b)
    rw [← Function.iterate_add_apply] at h₁
    exact hG.up (i := 1 + i) (by omega) (by omega)
  refine HasBoundedRationalExpression2.sum2 hG (i := i + 2) hcard fun j hj => ?_
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact HasBoundedRationalExpression2.mul hG (i := i + 1) (HasBoundedRationalExpression2.up hG (ha j) (Nat.le_succ i))
    (HasBoundedRationalExpression2.pow hG hWitness (hj'.trans hd))

theorem aeval {p : F[X]} (h : HasBoundedRationalExpression2 F J x y (G^[i] b) w) (hp : (scaledHeightSize F J).doubleCoverPoly.size p ≤ G^[i] b) :
    HasBoundedRationalExpression2 F J x y (G^[i + 5] b) (Polynomial.aeval w p) := by
  rw [aeval_def, eval₂_eq_sum_range]
  refine HasBoundedRationalExpression2.up hG (finset_sum_mul_pow hG (i := i + 1) ?_ ?_ ?_) (by omega)
  · exact hG.up ((scaledHeightSize F J).natDegree_le2 hG hp) (Nat.le_succ i)
  · exact fun j => const ((scaledHeightSize F J).size_coeff_le_iterate hG hp j)
  · exact HasBoundedRationalExpression2.up hG h (Nat.le_succ i)

theorem aevalAeval2 {P : F[X][Y]} (hu : HasBoundedRationalExpression2 F J x y (G^[i] b) u)
    (hWitness : HasBoundedRationalExpression2 F J x y (G^[i] b) v) (hP : (scaledHeightSize F J).bivariatePolySize.size P ≤ G^[i] b) :
    HasBoundedRationalExpression2 F J x y (G^[i + 10] b) (Polynomial.aevalAeval u v P) := by
  have e : Polynomial.aevalAeval u v P =
      ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.aeval u (P.coeff j) * v ^ j := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  rw [e]
  refine HasBoundedRationalExpression2.up hG (finset_sum_mul_pow hG (i := i + 6) ?_ ?_ ?_) (by omega)
  · exact hG.up ((scaledHeightSize F J).doubleCoverPoly.natDegree_le2 hG hP) (by omega)
  · exact fun j => HasBoundedRationalExpression2.aeval hG (i := i + 1) (HasBoundedRationalExpression2.up hG hu (Nat.le_succ i))
      ((scaledHeightSize F J).doubleCoverPoly.size_coeff_le_iterate hG hP j)
  · exact HasBoundedRationalExpression2.up hG hWitness (by omega)

theorem trans (h : HasBoundedRationalExpression2 F J u v (G^[i] b) w) (hu : HasBoundedRationalExpression2 F J x y (G^[i] b) u)
    (hWitness : HasBoundedRationalExpression2 F J x y (G^[i] b) v) : HasBoundedRationalExpression2 F J x y (G^[i + 11] b) w := by
  obtain ⟨P, Q, hP, hQ, hNonneg60, e⟩ := h
  have hw : w = Polynomial.aevalAeval u v P / Polynomial.aevalAeval u v Q := by
    rw [← e, mul_div_cancel_right₀ _ hNonneg60]
  rw [hw]
  exact HasBoundedRationalExpression2.isBetweenAt_of_affine hG (i := i + 10) (HasBoundedRationalExpression2.aevalAeval2 hG hu hWitness hP)
    (HasBoundedRationalExpression2.aevalAeval2 hG hu hWitness hQ)

theorem exists_common_denominator15 {α : Type*} [Finite α] {f : α → K} (hα : Nat.card α ≤ G^[i] b)
    (hf : ∀ a, HasBoundedRationalExpression2 F J x y (G^[i] b) (f a)) :
    ∃ (P : α → F[X][Y]) (Q : F[X][Y]), (∀ a, (scaledHeightSize F J).bivariatePolySize.size (P a) ≤ G^[i + 2] b) ∧
      (scaledHeightSize F J).bivariatePolySize.size Q ≤ G^[i + 2] b ∧ Polynomial.aevalAeval x y Q ≠ 0 ∧
      ∀ a, f a * Polynomial.aevalAeval x y Q = Polynomial.aevalAeval x y (P a) := by
  classical
  have := Fintype.ofFinite α
  unfold HasBoundedRationalExpression2 at hf
  choose P Q hP hQ hNonneg60 e using hf
  have hcard : (Finset.univ : Finset α).card ≤ G^[i] b := by
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hEraseCard : ∀ a, (Finset.univ.erase a).card ≤ G^[i] b := fun a => Finset.card_erase_le.trans hcard
  refine ⟨fun a => P a * ∏ c ∈ Finset.univ.erase a, Q c, ∏ c, Q c, fun a => ?_, ?_, ?_, fun a => ?_⟩
  · exact (scaledHeightSize F J).bivariatePolySize.val_prod_le_add hG (hG.up (hP a) (Nat.le_succ i))
      ((scaledHeightSize F J).bivariatePolySize.size_prod_le_iterate hG (hEraseCard a) fun c _ => hQ c)
  · exact hG.up ((scaledHeightSize F J).bivariatePolySize.size_prod_le_iterate hG hcard fun c _ => hQ c) (Nat.le_succ _)
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun c _ => hNonneg60 c
  · rw [map_mul, map_prod, map_prod,
      ← Finset.mul_prod_erase Finset.univ (fun c => Polynomial.aevalAeval x y (Q c)) (Finset.mem_univ a),
      ← mul_assoc, e a]

end HasBoundedRationalExpression2

end ArithmeticCore.FrobeniusProjectiveFiltration
