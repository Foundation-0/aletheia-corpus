/- Reading edition
Derives size bounds for arithmetic operations on quotients of evaluated bivariate
polynomials and converts them into bounds indexed by iterates of a growth function.
-/

module
public import P.Arithmetic.B.BoundedRationalBasisRepresentations

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta NumberField Polynomial
open scoped Polynomial.Bivariate

namespace HasBoundedRationalExpression2

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K} {n : ℕ}
  {w w' : K}

theorem topPath : HasBoundedRationalExpression2 F J x y n 0 :=
  ⟨0, 1, by simp, by simp, by simp, by simp⟩

theorem one2 : HasBoundedRationalExpression2 F J x y n 1 :=
  ⟨1, 1, by simp, by simp, by simp, by simp⟩

theorem eval {P : F[X][Y]} (hP : (scaledHeightSize F J).bivariatePolySize.size P ≤ n) :
    HasBoundedRationalExpression2 F J x y n (aevalAeval x y P) :=
  ⟨P, 1, hP, by simp, by simp, by simp⟩

theorem const {c : F} (hc : (scaledHeightSize F J).size c ≤ n) : HasBoundedRationalExpression2 F J x y n (algebraMap F K c) := by
  refine ⟨C (C c), 1, ?_, by simp, by simp, by simp⟩
  exact ((scaledHeightSize F J).doubleCoverPoly.polySize_C_le (C c)).trans (((scaledHeightSize F J).polySize_C_le c).trans hc)

theorem natCast {N : ℕ} (hN : N ≤ n) : HasBoundedRationalExpression2 F J x y n (N : K) := by
  have := const (x := x) (y := y) (K := K) (J := J) (((scaledHeightSize F J).size_natCast_le N).trans hN)
  rwa [map_natCast] at this

theorem neg2 (h : HasBoundedRationalExpression2 F J x y n w) : HasBoundedRationalExpression2 F J x y n (-w) := by
  obtain ⟨P, Q, hP, hQ, hNonneg60, hw⟩ := h
  refine ⟨-P, Q, by rwa [RingSize2.bounded_add10], hQ, hNonneg60, ?_⟩
  rw [map_neg, ← hw, neg_mul]

theorem inv2 (h : HasBoundedRationalExpression2 F J x y n w) : HasBoundedRationalExpression2 F J x y n w⁻¹ := by
  by_cases hw0 : w = 0
  · rw [hw0, inv_zero]
    exact topPath
  · obtain ⟨P, Q, hP, hQ, hNonneg60, hw⟩ := h
    have hP0 : aevalAeval x y P ≠ 0 := hw ▸ mul_ne_zero hw0 hNonneg60
    exact ⟨Q, P, hQ, hP, hP0, by rw [← hw, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]⟩

private theorem add_size_bound {m m' : ℕ} (h : HasBoundedRationalExpression2 F J x y m w) (h' : HasBoundedRationalExpression2 F J x y m' w') :
    HasBoundedRationalExpression2 F J x y (m + m' + 1) (w + w') := by
  obtain ⟨P, Q, hP, hQ, hNonneg60, hw⟩ := h
  obtain ⟨P', Q', hP', hQ', hPQ4, hw'⟩ := h'
  refine ⟨P * Q' + P' * Q, Q * Q', ?_, ?_, ?_, ?_⟩
  · have h0 : (scaledHeightSize F J).bivariatePolySize.size (P * Q' + P' * Q) ≤
        max ((scaledHeightSize F J).bivariatePolySize.size (P * Q')) ((scaledHeightSize F J).bivariatePolySize.size (P' * Q)) + 1 :=
      (scaledHeightSize F J).doubleCoverPoly.polySize_add_le_max _ _
    have h1 := (scaledHeightSize F J).bivariatePolySize.bounded_mul5 P Q'
    have h2 := (scaledHeightSize F J).bivariatePolySize.bounded_mul5 P' Q
    omega
  · have := (scaledHeightSize F J).bivariatePolySize.bounded_mul5 Q Q'
    omega
  · rw [map_mul]
    exact mul_ne_zero hNonneg60 hPQ4
  · rw [map_add, map_mul, map_mul, map_mul, ← hw, ← hw']
    ring

private theorem mul9 {m m' : ℕ} (h : HasBoundedRationalExpression2 F J x y m w) (h' : HasBoundedRationalExpression2 F J x y m' w') :
    HasBoundedRationalExpression2 F J x y (m + m') (w * w') := by
  obtain ⟨P, Q, hP, hQ, hNonneg60, hw⟩ := h
  obtain ⟨P', Q', hP', hQ', hPQ4, hw'⟩ := h'
  refine ⟨P * P', Q * Q', ?_, ?_, ?_, ?_⟩
  · exact ((scaledHeightSize F J).bivariatePolySize.bounded_mul5 P P').trans (by omega)
  · exact ((scaledHeightSize F J).bivariatePolySize.bounded_mul5 Q Q').trans (by omega)
  · rw [map_mul]
    exact mul_ne_zero hNonneg60 hPQ4
  · rw [map_mul, map_mul, ← hw, ← hw']
    ring

private theorem pow_size_bound {m : ℕ} (h : HasBoundedRationalExpression2 F J x y m w) (k : ℕ) :
    HasBoundedRationalExpression2 F J x y (k * m) (w ^ k) := by
  induction k with
  | zero =>
    rw [zero_mul, pow_zero]
    exact one2
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact mul9 ih h

private theorem finset_sum18 {β : Type*} {m : ℕ} (s : Finset β) {u : β → K} :
    (∀ a ∈ s, HasBoundedRationalExpression2 F J x y m (u a)) → HasBoundedRationalExpression2 F J x y (s.card * (m + 1)) (∑ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.card_empty, zero_mul, Finset.sum_empty]
    exact topPath
  | @insert a s ha ih =>
    intro hu
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    refine (add_size_bound (hu a (Finset.mem_insert_self a s)) (ih fun c hc => hu c (Finset.mem_insert_of_mem hc))).mono ?_
    exact Nat.le_of_eq (by ring)

private theorem prod_size_bound {β : Type*} {m : ℕ} (s : Finset β) {u : β → K} :
    (∀ a ∈ s, HasBoundedRationalExpression2 F J x y m (u a)) → HasBoundedRationalExpression2 F J x y (s.card * m) (∏ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.card_empty, zero_mul, Finset.prod_empty]
    exact one2
  | @insert a s ha ih =>
    intro hu
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine (mul9 (hu a (Finset.mem_insert_self a s)) (ih fun c hc => hu c (Finset.mem_insert_of_mem hc))).mono ?_
    exact Nat.le_of_eq (by ring)

variable {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} {α : Type*}
include hG

private theorem le_next_iterate_of_le_add_two_sq {m : ℕ} (hm : m ≤ (G^[i] b + 2) ^ 2) : m ≤ G^[i + 1] b :=
  hm.trans (hG.mul_le_next_iterate2 (x := G^[i] b + 2) (y := 2) le_rfl (by omega))

theorem up {j : ℕ} (h : HasBoundedRationalExpression2 F J x y (G^[i] b) w) (hij : i ≤ j) :
    HasBoundedRationalExpression2 F J x y (G^[j] b) w :=
  h.mono (hG.iterate_growth_le_tower hij le_rfl)

theorem left : HasBoundedRationalExpression2 F J x y (G^[i + 1] b) x := by
  refine ⟨C X, 1, ?_, by simp, by simp, by rw [map_one, mul_one, aevalAeval_X]⟩
  exact ((scaledHeightSize F J).doubleCoverPoly.polySize_C_le X).trans ((scaledHeightSize F J).polySize_X_le.trans hG.one_le_bound3)

theorem right : HasBoundedRationalExpression2 F J x y (G^[i + 1] b) y := by
  refine ⟨X, 1, ?_, by simp, by simp, by rw [map_one, mul_one, aevalAeval_Y]⟩
  exact (scaledHeightSize F J).doubleCoverPoly.polySize_X_le.trans hG.one_le_bound3

theorem add (h : HasBoundedRationalExpression2 F J x y (G^[i] b) w) (h' : HasBoundedRationalExpression2 F J x y (G^[i] b) w') :
    HasBoundedRationalExpression2 F J x y (G^[i + 1] b) (w + w') :=
  (add_size_bound h h').mono (le_next_iterate_of_le_add_two_sq hG (by nlinarith))

theorem sub2 (h : HasBoundedRationalExpression2 F J x y (G^[i] b) w) (h' : HasBoundedRationalExpression2 F J x y (G^[i] b) w') :
    HasBoundedRationalExpression2 F J x y (G^[i + 1] b) (w - w') := by
  rw [sub_eq_add_neg]
  exact add hG h h'.neg2

theorem mul (h : HasBoundedRationalExpression2 F J x y (G^[i] b) w) (h' : HasBoundedRationalExpression2 F J x y (G^[i] b) w') :
    HasBoundedRationalExpression2 F J x y (G^[i + 1] b) (w * w') :=
  (mul9 h h').mono (hG.val_add_le le_rfl le_rfl)

theorem isBetweenAt_of_affine (h : HasBoundedRationalExpression2 F J x y (G^[i] b) w) (h' : HasBoundedRationalExpression2 F J x y (G^[i] b) w') :
    HasBoundedRationalExpression2 F J x y (G^[i + 1] b) (w / w') := by
  rw [div_eq_mul_inv]
  exact mul hG h h'.inv2

theorem smul {c : F} (h : HasBoundedRationalExpression2 F J x y (G^[i] b) w) (hc : (scaledHeightSize F J).size c ≤ G^[i] b) :
    HasBoundedRationalExpression2 F J x y (G^[i + 1] b) (c • w) := by
  rw [Algebra.smul_def]
  exact mul hG (const hc) h

theorem pow {k : ℕ} (h : HasBoundedRationalExpression2 F J x y (G^[i] b) w) (hk : k ≤ G^[i] b) :
    HasBoundedRationalExpression2 F J x y (G^[i + 1] b) (w ^ k) :=
  (pow_size_bound h k).mono (hG.val_prod_le_add hk le_rfl)

theorem sum2 {s : Finset α} {u : α → K} (hs : s.card ≤ G^[i] b)
    (hu : ∀ a ∈ s, HasBoundedRationalExpression2 F J x y (G^[i] b) (u a)) :
    HasBoundedRationalExpression2 F J x y (G^[i + 1] b) (∑ a ∈ s, u a) :=
  (finset_sum18 s hu).mono (le_next_iterate_of_le_add_two_sq hG (by nlinarith [Nat.mul_le_mul_right (G^[i] b + 1) hs]))

theorem abelianProd {s : Finset α} {u : α → K} (hs : s.card ≤ G^[i] b)
    (hu : ∀ a ∈ s, HasBoundedRationalExpression2 F J x y (G^[i] b) (u a)) :
    HasBoundedRationalExpression2 F J x y (G^[i + 1] b) (∏ a ∈ s, u a) :=
  (prod_size_bound s hu).mono (hG.val_prod_le_add hs le_rfl)

theorem sum_smul4 [Fintype α] {c : α → F} {u : α → K} (hα : Nat.card α ≤ G^[i] b)
    (hc : ∀ a, (scaledHeightSize F J).size (c a) ≤ G^[i] b) (hu : ∀ a, HasBoundedRationalExpression2 F J x y (G^[i] b) (u a)) :
    HasBoundedRationalExpression2 F J x y (G^[i + 2] b) (∑ a, c a • u a) :=
  sum2 hG (i := i + 1) (hG.up (hG.card_univ_le_iterate hα) (by omega)) fun a _ => smul hG (hu a) (hc a)

end HasBoundedRationalExpression2

end ArithmeticCore.FrobeniusProjectiveFiltration
