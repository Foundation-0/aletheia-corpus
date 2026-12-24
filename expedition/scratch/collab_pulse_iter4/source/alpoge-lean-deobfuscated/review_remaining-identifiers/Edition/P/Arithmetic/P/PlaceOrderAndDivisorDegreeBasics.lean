/- Reading edition
Derives elementary facts about place orders from multiplicativity and related hypotheses,
including inverses, powers, negation, constants, residue values of sums and products,
divisor degree additivity, and Riemann–Roch space monotonicity.
-/

import P.Arithmetic.C.CurveFunctionFieldStatementCatalog

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

set_option linter.unusedSectionVars false

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (P : Place5 k F)

namespace Place5

theorem upperTail_zero2 (n : ℤ) : P.OrderAtLeast3 n 0 := Or.inl rfl

theorem bounded_mono232 {n m : ℤ} {a : F} (h : n ≤ m) (ha : P.OrderAtLeast3 m a) : P.OrderAtLeast3 n a :=
  ha.imp_right fun h' => le_trans h h'

theorem upperTail_iff_of_ne_zero {n : ℤ} {a : F} (ha : a ≠ 0) : P.OrderAtLeast3 n a ↔ n ≤ P.order3 a :=
  ⟨fun h => h.resolve_left ha, Or.inr⟩

theorem order_one13 (hM : OrderMul) : P.order3 (1 : F) = 0 := by
  have h := hM k F P 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

theorem valuation_order_inv (hM : OrderMul) {a : F} (ha : a ≠ 0) : P.order3 a⁻¹ = -P.order3 a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, P.order_one13 hM] at h
  omega

theorem order_div9 (hM : OrderMul) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    P.order3 (a / b) = P.order3 a - P.order3 b := by
  rw [div_eq_mul_inv, hM k F P a b⁻¹ ha (inv_ne_zero hb), P.valuation_order_inv hM hb]
  ring

theorem order_pow18 (hM : OrderMul) {a : F} (ha : a ≠ 0) (n : ℕ) : P.order3 (a ^ n) = n * P.order3 a := by
  induction n with
  | zero => simp [P.order_one13 hM]
  | succ n ih =>
    rw [pow_succ, hM k F P _ _ (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem order_zpow2 (hM : OrderMul) {a : F} (ha : a ≠ 0) (n : ℤ) : P.order3 (a ^ n) = n * P.order3 a := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, P.order_pow18 hM ha]
  · rw [zpow_neg, zpow_natCast, P.valuation_order_inv hM (pow_ne_zero m ha), P.order_pow18 hM ha]
    ring

theorem order_neg_one (hM : OrderMul) : P.order3 (-1 : F) = 0 := by
  have h := hM k F P (-1) (-1) (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
  rw [neg_one_mul, neg_neg, P.order_one13 hM] at h
  omega

theorem order_neg10 (hM : OrderMul) (a : F) : P.order3 (-a) = P.order3 a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [← neg_one_mul, hM k F P _ _ (neg_ne_zero.mpr one_ne_zero) ha, P.order_neg_one hM, zero_add]

theorem bounded_neg7 (hM : OrderMul) {n : ℤ} {a : F} (ha : P.OrderAtLeast3 n a) : P.OrderAtLeast3 n (-a) := by
  rcases ha with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (by rwa [P.order_neg10 hM])

theorem bounded_sub8 (hM : OrderMul) (hA : upperTailAdd) {n : ℤ} {a b : F} (ha : P.OrderAtLeast3 n a) (hb : P.OrderAtLeast3 n b) :
    P.OrderAtLeast3 n (a - b) := by
  rw [sub_eq_add_neg]
  exact hA k F P n a _ ha (P.bounded_neg7 hM hb)

theorem bounded_mul67 (hM : OrderMul) {n m : ℤ} {a b : F} (ha : P.OrderAtLeast3 n a) (hb : P.OrderAtLeast3 m b) :
    P.OrderAtLeast3 (n + m) (a * b) := by
  rcases ha with h | h
  · exact Or.inl (by simp [h])
  rcases hb with h' | h'
  · exact Or.inl (by simp [h'])
  by_cases ha0 : a = 0
  · exact Or.inl (by simp [ha0])
  by_cases hcNe9 : b = 0
  · exact Or.inl (by simp [hcNe9])
  exact Or.inr (by rw [hM k F P a b ha0 hcNe9]; omega)

theorem order_const_mul (hM : OrderMul) (hC : orderConstZero) {c : k} (hc : c ≠ 0) (a : F) :
    P.order3 (algebraMap k F c * a) = P.order3 a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [hM k F P _ _ ((map_ne_zero _).mpr hc) ha, hC k F P c hc, zero_add]

theorem ordGe_zero_algebraMap (hC : orderConstZero) (c : k) : P.OrderAtLeast3 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · exact Or.inr (by rw [hC k F P c hc])

theorem bounded_sum27 (hA : upperTailAdd) {ι : Type} (s : Finset ι) (n : ℤ) (f : ι → F)
    (h : ∀ i ∈ s, P.OrderAtLeast3 n (f i)) : P.OrderAtLeast3 n (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact hA k F P n _ _ (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem eq_zero_of_const_upperTail_one (hC : orderConstZero) {c : k} (h : P.OrderAtLeast3 1 (algebraMap k F c)) : c = 0 := by
  by_contra hc
  rcases h with h | h
  · exact hc ((map_eq_zero_iff _ (algebraMap k F).injective).mp h)
  · rw [hC k F P c hc] at h
    omega

theorem order_uniformizer (hP : existsUniformizer) : P.order3 P.uniformizer5 = 1 := by
  have h : ∃ z : F, P.order3 z = 1 := hP k F P
  unfold uniformizer5
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem uniformizer_ne_zero4 (hP : existsUniformizer) : P.uniformizer5 ≠ 0 := by
  intro h
  have := P.order_uniformizer hP
  rw [h] at this
  unfold order3 at this
  simp only [ZeroMemClass.zero_mem, if_true] at this
  unfold idealOrder2 at this
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs] at this
  simp at this

theorem sub_val_upperTail (hV : subValUpperTailOne) {a : F} (ha : P.OrderAtLeast3 0 a) :
    P.OrderAtLeast3 1 (a - algebraMap k F (P.val a)) := hV k F P a ha

theorem val_eq_measure (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (hV : subValUpperTailOne) {a : F} {c : k}
    (h : P.OrderAtLeast3 1 (a - algebraMap k F c)) : P.val a = c := by
  have ha : P.OrderAtLeast3 0 a := by
    have h2 : a = (a - algebraMap k F c) + algebraMap k F c := by ring
    rw [h2]
    exact hA k F P 0 _ _ (P.bounded_mono232 (by norm_num) h) (P.ordGe_zero_algebraMap hC c)
  have h1 := P.sub_val_upperTail hV ha
  have h3 := P.bounded_sub8 hM hA h h1
  have h4 : a - algebraMap k F c - (a - algebraMap k F (P.val a)) =
      algebraMap k F (P.val a - c) := by rw [map_sub]; ring
  rw [h4] at h3
  exact sub_eq_zero.mp (P.eq_zero_of_const_upperTail_one hC h3)

theorem valuation_algebraMap_eq_one3 (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (hV : subValUpperTailOne) (c : k) :
    P.val (algebraMap k F c) = c :=
  P.val_eq_measure hM hA hC hV (Or.inl (sub_self _))

theorem val_add16 (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (hV : subValUpperTailOne) {a b : F}
    (ha : P.OrderAtLeast3 0 a) (hb : P.OrderAtLeast3 0 b) : P.val (a + b) = P.val a + P.val b := by
  apply P.val_eq_measure hM hA hC hV
  have h : a + b - algebraMap k F (P.val a + P.val b) =
      (a - algebraMap k F (P.val a)) + (b - algebraMap k F (P.val b)) := by rw [map_add]; ring
  rw [h]
  exact hA k F P 1 _ _ (P.sub_val_upperTail hV ha) (P.sub_val_upperTail hV hb)

theorem val_mul50 (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (hV : subValUpperTailOne) {a b : F}
    (ha : P.OrderAtLeast3 0 a) (hb : P.OrderAtLeast3 0 b) : P.val (a * b) = P.val a * P.val b := by
  apply P.val_eq_measure hM hA hC hV
  have h : a * b - algebraMap k F (P.val a * P.val b) =
      (a - algebraMap k F (P.val a)) * b + algebraMap k F (P.val a) * (b - algebraMap k F (P.val b)) := by
    rw [map_mul]; ring
  rw [h]
  refine hA k F P 1 _ _ ?_ ?_
  · simpa using P.bounded_mul67 hM (P.sub_val_upperTail hV ha) hb
  · simpa using P.bounded_mul67 hM (P.ordGe_zero_algebraMap hC (P.val a)) (P.sub_val_upperTail hV hb)

end Place5

theorem Divisor2.degree_add3 (D E : Divisor2 k F) : (D + E).indexWeight = D.indexWeight + E.indexWeight := by
  unfold Divisor2.indexWeight
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem Divisor2.degree_neg2 (D : Divisor2 k F) : (-D).indexWeight = -D.indexWeight := by
  unfold Divisor2.indexWeight
  rw [Finsupp.sum_neg_index (fun _ => rfl)]
  simp [Finsupp.sum]

theorem Divisor2.degree_sub (D E : Divisor2 k F) : (D - E).indexWeight = D.indexWeight - E.indexWeight := by
  rw [sub_eq_add_neg, Divisor2.degree_add3, Divisor2.degree_neg2, sub_eq_add_neg]

theorem Divisor2.degree_zsmul (n : ℤ) (D : Divisor2 k F) : (n • D).indexWeight = n * D.indexWeight := by
  unfold Divisor2.indexWeight
  rw [Finsupp.sum_smul_index (fun _ => rfl)]
  simp [Finsupp.sum, Finset.mul_sum]

theorem riemann_roch_space_mono (hI : memRRSpaceIff) {D E : Divisor2 k F} (h : D ≤ E) : riemannRochSpace2 k D ≤ riemannRochSpace2 k E := by
  intro f hf
  rw [hI k F] at hf ⊢
  intro P
  exact P.bounded_mono232 (by have := h P; omega) (hf P)

theorem const_mem_rrSpace_zero (hI : memRRSpaceIff) (hC : orderConstZero) (c : k) : algebraMap k F c ∈ riemannRochSpace2 k 0 := by
  rw [hI k F]
  intro P
  simpa using P.ordGe_zero_algebraMap hC c


theorem Place5.ext_of_valuation_subring_eq {P Q : Place5 k F} (h : P.R = Q.R) : P = Q := by
  obtain ⟨R, h1, h2⟩ := P
  obtain ⟨R', hRFirst, h2'⟩ := Q
  simp only at h
  subst h
  rfl

theorem Divisor2.assemble_apply (φ : Place5 k F → ℤ) (h : (Function.support φ).Finite) (P : Place5 k F) :
    Divisor2.ofFunctionOrZero φ P = φ P := by
  unfold Divisor2.ofFunctionOrZero
  rw [dif_pos h]
  rfl

theorem principal_divisor_apply2 (hDataZ : orderFiniteSupport) {f : F} (hf : f ≠ 0) (P : Place5 k F) : principalDivisor k f P = P.order3 f :=
  Divisor2.assemble_apply _ (hDataZ k F f hf) P

end ArithmeticCore.ValuedFunctionFields
