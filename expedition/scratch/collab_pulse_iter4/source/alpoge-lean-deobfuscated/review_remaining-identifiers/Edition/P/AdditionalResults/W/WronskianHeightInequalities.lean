/- Reading edition
Defines Wronskian determinants of iterated derivations, shows nonvanishing for linearly
independent families, bounds their orders at each place, and combines these bounds to
compare heights with the canonical degree for linear relations.
-/

import P.AdditionalResults.D.DerivationsAndCanonicalDegree

namespace ArithmeticBackground
variable {k Φ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [OneVariableFunctionField k Φ]

def wronskian3 {r : ℕ} (D : Derivation k Φ Φ) (m : Fin r → Φ) : Φ :=
  (Matrix.of fun i j : Fin r => D^[i] (m j)).det

theorem wronskian_ne_zero2 {D : Derivation k Φ Φ} (hD : D ≠ 0) {r : ℕ} {m : Fin r → Φ}
    (hm : LinearIndependent k m) : wronskian3 D m ≠ 0 := by
  have key : ∀ g : Fin r → Φ, (∀ i < r, ∑ j, D^[i] (m j) * g j = 0) → g = 0 := by
    induction r with
    | zero => exact fun g _ => Subsingleton.elim _ _
    | succ r ih =>
      have h0 : ∀ g : Fin (r + 1) → Φ, g 0 = 0 → (∀ i < r, ∑ j, D^[i] (m j) * g j = 0) → g = 0 :=
        fun g hgNe8 h => funext (Fin.cases hgNe8 (congrFun (ih (hm.comp _ (Fin.succ_injective r))
          (fun j => g j.succ) fun i hi => by simpa [Fin.sum_univ_succ, hgNe8] using h i hi)))
      intro g h
      refine h0 g (by_contra fun hgNe8 => ?_) fun i hi => h i (by omega)
      have h1 : ∀ i < r + 1, ∑ j, D^[i] (m j) * (g j / g 0) = 0 := fun i hi => by
        simp [← mul_div_assoc, ← Finset.sum_div, h i hi]
      choose c hc using fun j => (derivation_eq_zero_iff_const hD _).1 (congrFun (h0 (fun j => D (g j / g 0))
        (by simp [hgNe8]) fun i hi => by
          have h2 := congrArg D (h1 i (by omega))
          have h3 := h1 (i + 1) (by omega)
          simp only [Function.iterate_succ_apply', mul_comm (D _)] at h3
          simpa only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, h3,
            add_zero, map_zero] using h2) j)
      have h2 := Fintype.linearIndependent_iff.1 hm c (by
        simpa [hc, Algebra.smul_def, mul_comm] using h1 0 (by omega)) 0
      simpa [h2, hgNe8] using hc 0
  intro h
  obtain ⟨g, hgNe8, hg⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  exact hgNe8 (key g fun i hi => congrFun hg ⟨i, hi⟩)

omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem wronskian_smul {r : ℕ} (D : Derivation k Φ Φ) (g a : Φ) (m : Fin r → Φ) :
    wronskian3 (g • D) (a • m) = a ^ r * g ^ r.choose 2 * wronskian3 D m := by
  have key : ∀ i : ℕ, ∃ c : ℕ → Φ, c i = a * g ^ i ∧ (∀ l, i < l → c l = 0) ∧
      ∀ u, (g • D)^[i] (a * u) = ∑ l ∈ Finset.range (i + 1), c l * D^[l] u := by
    intro i
    induction i with
    | zero => exact ⟨fun l => if l = 0 then a else 0, by simp, fun l hl => if_neg hl.ne', by simp⟩
    | succ i ih =>
      obtain ⟨c, h1, h2, h3⟩ := ih
      refine ⟨fun l => g * D (c l) + g * l.casesOn 0 c, by simp [h1, h2]; ring, ?_, fun u => ?_⟩
      · rintro (_ | l) hl
        · omega
        · simp [h2 (l + 1) (by omega), h2 l (by omega)]
      · simp only [add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_range_succ, Finset.sum_range_succ' _ (i + 1), h2 _ i.lt_succ_self,
          Function.iterate_succ_apply', h3, map_sum]
        simp only [map_zero, mul_zero, zero_mul, add_zero, Nat.rec_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Function.iterate_succ_apply', Derivation.smul_apply, Derivation.leibniz,
          smul_eq_mul]
        ring
  choose c h1 h2 h3 using key
  have h4 : (Matrix.of fun i j : Fin r => (g • D)^[i] ((a • m) j)) =
      (Matrix.of fun i l : Fin r => c i l) * Matrix.of fun i j : Fin r => D^[i] (m j) := by
    ext i j
    refine (h3 i (m j)).trans ((Finset.sum_subset (Finset.range_subset_range.2 i.2)
      fun l _ hl => ?_).trans (Finset.sum_range _))
    rw [h2 i l (by simpa using hl), zero_mul]
  rw [wronskian3, h4, Matrix.det_mul, Matrix.det_of_isLowerTriangular
    (Matrix.of fun i l : Fin r => c i l) fun i j h => h2 i j h]
  simp only [Matrix.of_apply, h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum, wronskian3]
  rw [← Finset.sum_range fun i => i, Finset.sum_range_id, Nat.choose_two_right]

omit [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ] in
theorem ordGe_wronskian {r : ℕ} (v : IndexSet k Φ) (D : Derivation k Φ Φ) (m : Fin r → Φ) (n : Fin r → ℤ)
    (hm : ∀ j, v.OrderGE (m j) (n j)) (hD : ∀ j u, v.OrderGE u (n j) → v.OrderGE (D u) (n j)) :
    v.OrderGE (wronskian3 D m) (∑ j, n j) := by
  have h : ∀ (i : ℕ) j, v.OrderGE (D^[i] (m j)) (n j) := fun i j => by
    induction i with
    | zero => exact hm j
    | succ i ih => exact Function.iterate_succ_apply' D i _ ▸ hD j _ ih
  rw [wronskian3, Matrix.det_apply']
  refine IndexSet.OrderGE.sum2 fun σ _ => ?_
  simpa using (v.ordGe_zero_algebraMap ((Equiv.Perm.sign σ : ℤ) : k)).mul
    (IndexSet.OrderGE.abelianProd (s := Finset.univ) fun j _ => h (σ j) j)

theorem ord_wronskian_lower_bounds (v : IndexSet k Φ) {D : Derivation k Φ Φ} (hD : D ≠ 0) {r : ℕ} {m : Fin r → Φ}
    (hm : wronskian3 D m ≠ 0) : (∀ n, (∀ j, v.OrderGE (m j) n) → r * n + r.choose 2 * v.derivOrd D ≤ v.ord2 (wronskian3 D m)) ∧
      ∑ j, v.ord2 (m j) + r.choose 2 * (v.derivOrd D - 1) ≤ v.ord2 (wronskian3 D m) := by
  have t0 := v.uniformizer_ne_zero3
  have d0 := (v.ord_derivation_of_ord_ne_zero hD (u := v.uniformizer) (by simp)).1
  have key : ∀ g a : Φ, g ≠ 0 → a ≠ 0 → ∀ n, v.OrderGE (wronskian3 (g • D) (a • m)) n →
      n ≤ r * v.ord2 a + r.choose 2 * v.ord2 g + v.ord2 (wronskian3 D m) := fun g a hg ha n h => by
    have h1 := mul_ne_zero (pow_ne_zero r ha) (pow_ne_zero (r.choose 2) hg)
    rwa [wronskian_smul, v.ordGe_iff_le_ord (mul_ne_zero h1 hm), v.order_mul6 h1 hm,
      v.order_mul6 (pow_ne_zero r ha) (pow_ne_zero _ hg), v.order_pow_mul, v.order_pow_mul] at h
  refine ⟨fun n hn => ?_, ?_⟩
  · have := key _ _ (inv_ne_zero d0) (zpow_ne_zero (-n) t0) _ (ordGe_wronskian v _ _ (fun _ => 0)
      (fun j => by simpa using (v.ordGe_ord_self (v.uniformizer ^ (-n))).mul (hn j)) fun _ u hu => by
        simpa [IndexSet.derivOrd] using (v.ordGe_ord_self (D v.uniformizer)⁻¹).mul (v.order_ge_derivation_of_regular D hu))
    simp [IndexSet.derivOrd] at this ⊢
    linarith
  · have := key _ _ (div_ne_zero t0 d0) one_ne_zero _ (ordGe_wronskian v _ _ (fun j => v.ord2 (m j))
      (fun j => by simpa using v.ordGe_ord_self (m j)) fun _ u hu =>
        ((v.ordGe_ord_self (v.uniformizer / D v.uniformizer)).mul (v.ordGe_derivation D hu)).mono (by
          simp [v.order_div2 t0 d0, IndexSet.derivOrd]))
    simp [v.order_div2 t0 d0, IndexSet.derivOrd] at this ⊢
    linarith

theorem choose_mul_canonical_le_height {r : ℕ} (m : Fin r → Φ) (hm : LinearIndependent k m) :
    (r.choose 2 : ℤ) * ratIndicator k Φ ≤ r * ht k m := by
  have hW := wronskian_ne_zero2 shift_derivation_ne_zero hm
  have h1 : Function.HasFiniteSupport fun v : IndexSet k Φ => r * -v.placeOrder3 m :=
    (finite_minOrd_ne_zero m).subset fun v hWitness => neg_ne_zero.1 (right_ne_zero_of_mul hWitness)
  have h2 : Function.HasFiniteSupport fun v : IndexSet k Φ => v.ord2 (wronskian3 (shiftDerivation k Φ) m) := finite_ord_ne_zero _
  rw [← add_zero (r * ht k m), ← finsum_ord_eq_zero (k := k) (wronskian3 (shiftDerivation k Φ) m), ratIndicator, ht, mul_finsum, mul_finsum,
    ← finsum_add_distrib h1 h2]
  refine finsum_le_finsum ((finite_derivOrd_ne_zero _).subset fun v hWitness => right_ne_zero_of_mul hWitness) (h1.add h2)
    fun v => ?_
  linarith [(ord_wronskian_lower_bounds v shift_derivation_ne_zero hW).1 _ (v.ordGe_minOrd m)]

theorem height_le_of_linear_relation {r : ℕ} (m : Fin (r + 1) → Φ) (c : Fin (r + 1) → k) (hr : 0 < r) (hc : ∀ j, c j ≠ 0)
    (hsum : ∑ j, c j • m j = 0) (hm : LinearIndependent k fun j : Fin r => m j.succ) (S : Finset (IndexSet k Φ))
    (hS : ∀ v : IndexSet k Φ, v ∉ S → ∀ i j, v.ord2 (m i) = v.ord2 (m j)) :
    ht k m ≤ (r.choose 2 : ℤ) * (S.card - ratIndicator k Φ) := by
  classical
  have hW := wronskian_ne_zero2 shift_derivation_ne_zero hm
  have m0 : m 0 = ∑ j : Fin r, (-c j.succ / c 0) • m j.succ := by
    rw [Fin.sum_univ_succ, add_eq_zero_iff_eq_neg, ← eq_inv_smul_iff₀ (hc 0)] at hsum
    simp [hsum, Finset.smul_sum, smul_smul, div_eq_inv_mul]
  have hUpdateEq : ∀ j : Fin r, wronskian3 (shiftDerivation k Φ) (Function.update (fun j : Fin r => m j.succ) j (m 0)) =
      algebraMap k Φ (-c j.succ / c 0) * wronskian3 (shiftDerivation k Φ) fun j : Fin r => m j.succ := fun j => by
    refine Eq.trans (congrArg Matrix.det (Matrix.ext fun a b => ?_))
      (Matrix.det_updateCol_sum _ j fun i => algebraMap k Φ (-c i.succ / c 0))
    rw [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
    split_ifs
    · have := Module.End.pow_apply (shiftDerivation k Φ).toLinearMap a
      simp only [Derivation.coeFn_coe] at this
      simp only [m0, Matrix.of_apply, ← this, map_sum, map_smul, algebraMap_smul]
    · rfl
  have key : ∀ v : IndexSet k Φ, -v.placeOrder3 m + ∑ j, v.ord2 (m j) ≤
      r.choose 2 * ((if v ∈ S then 1 else 0) - v.derivOrd (shiftDerivation k Φ)) +
        v.ord2 (wronskian3 (shiftDerivation k Φ) fun j : Fin r => m j.succ) := fun v => by
    obtain ⟨i, -, hi⟩ := v.exists_coord_attaining_minOrd (y := m) fun h => hm.ne_zero ⟨0, hr⟩ (congrFun h _)
    split_ifs with hWitness
    · rw [Fin.sum_univ_succ, ← hi]
      cases i using Fin.cases with
      | zero => linarith [(ord_wronskian_lower_bounds v shift_derivation_ne_zero hW).2]
      | succ j =>
        have c0 : algebraMap k Φ (-c j.succ / c 0) ≠ 0 := by simp [hc]
        have h1 := (ord_wronskian_lower_bounds v shift_derivation_ne_zero (hUpdateEq j ▸ mul_ne_zero c0 hW)).2
        rw [hUpdateEq, v.order_mul6 c0 hW, v.order_algebra_map] at h1
        simp only [Function.apply_update fun _ => v.ord2] at h1
        rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sum_sdiff_eq_sub (by simp),
          Finset.sum_singleton] at h1
        linarith
    · have h1 := (ord_wronskian_lower_bounds v shift_derivation_ne_zero hW).1 _ fun j => v.ordGe_minOrd m j.succ
      simp only [fun j => (hS v hWitness j i).trans hi, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
      linarith
  have f1 : Function.HasFiniteSupport fun v : IndexSet k Φ => -v.placeOrder3 m :=
    (finite_minOrd_ne_zero m).subset fun v hWitness => neg_ne_zero.1 hWitness
  have f2 : ∀ u, Function.HasFiniteSupport fun v : IndexSet k Φ => v.ord2 u := finite_ord_ne_zero
  have hSumFinSupp : Function.HasFiniteSupport fun v : IndexSet k Φ => ∑ j, v.ord2 (m j) :=
    (Set.finite_iUnion fun j => f2 (m j)).subset fun v hWitness =>
      let ⟨j, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hWitness; Set.mem_iUnion.2 ⟨j, h⟩
  have hIndFinSupp : Function.HasFiniteSupport fun v : IndexSet k Φ => if v ∈ S then (1 : ℤ) else 0 :=
    S.finite_toSet.subset fun v hWitness => by simpa using hWitness
  have hValFinSupp : Function.HasFiniteSupport fun v : IndexSet k Φ => v.derivOrd (shiftDerivation k Φ) := finite_derivOrd_ne_zero _
  have hFinSupp : Function.HasFiniteSupport fun v : IndexSet k Φ =>
      (r.choose 2 : ℤ) * ((if v ∈ S then 1 else 0) - v.derivOrd (shiftDerivation k Φ)) :=
    (hIndFinSupp.union hValFinSupp).subset fun v hWitness => Function.support_sub _ _ (right_ne_zero_of_mul hWitness)
  have h := finsum_le_finsum (f := fun v => _) (g := fun v => _) (f1.add hSumFinSupp) (hFinSupp.add (f2 _)) key
  simp only [Pi.add_apply] at h
  rw [finsum_add_distrib f1 hSumFinSupp, finsum_add_distrib hFinSupp (f2 _), ← mul_finsum, finsum_sub_distrib hIndFinSupp hValFinSupp,
    finsum_sum_comm _ _ fun j _ => f2 (m j),
    finsum_eq_sum_of_support_subset (s := S) (fun v => if v ∈ S then (1 : ℤ) else 0)
      fun v hWitness => by simpa using hWitness] at h
  simpa [finsum_ord_eq_zero, ht, ratIndicator] using h

end ArithmeticBackground
