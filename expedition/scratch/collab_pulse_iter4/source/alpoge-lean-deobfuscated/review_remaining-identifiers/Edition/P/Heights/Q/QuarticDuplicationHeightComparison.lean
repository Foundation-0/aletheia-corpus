/- Reading edition
Rewrites the diagonal addition law using fourth tensor powers and combines height
estimates to bound coordinate height above by canonical height plus an explicit error.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
set_option autoImplicit false

noncomputable section
open Matrix

namespace CanonicalHeights2.P.QuarticDuplication2

theorem ten_mul_le_power_tower_factorial (t : ℕ) (h : 10 ≤ t) : 10 * t ≤ (t ^ t ^ t ^ t ^ t).factorial := by
  have h0 : 0 < t := by omega
  have h1 : 2 ≤ t ^ t ^ t ^ t := le_trans (by omega) (Nat.le_self_pow (pow_pos h0 _).ne' t)
  calc 10 * t ≤ t * t := Nat.mul_le_mul_right t h
    _ = t ^ 2 := (pow_two t).symm
    _ ≤ t ^ t ^ t ^ t ^ t := Nat.pow_le_pow_right h0 h1
    _ ≤ _ := Nat.self_le_factorial _

variable {ι κ : Type}

theorem tensor_pow_ne_zero {x : ι → Q} (h : x ≠ 0) (e : ℕ) : tensorPower e x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  intro h0
  have h1 : ∏ _s : Fin e, x i = 0 := congrFun h0 fun _ => i
  exact Finset.prod_ne_zero_iff.2 (fun _ _ => hi) h1

theorem tensor_ne_zero2 {x : ι → Q} {y : κ → Q} (hx : x ≠ 0) (hy : y ≠ 0) : toTensor2 x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  intro h0
  have h1 : x i * y j = 0 := congrFun h0 (i, j)
  exact mul_ne_zero hi hj h1

theorem ne_zero_of_proportional {x y : ι → Q} (h : NonzeroScalarProportional x y) (hy : y ≠ 0) : x ≠ 0 := by
  obtain ⟨c, hc, rfl⟩ := h
  exact smul_ne_zero hc hy

theorem tensor_pow_smul (e : ℕ) (c : Q) (x : ι → Q) : tensorPower e (c • x) = c ^ e • tensorPower e x := by
  funext w
  simp [tensorPower, Finset.prod_mul_distrib]

def quarticDuplicationMatrix (L : BiquadraticMatrix ι) : Matrix (ι × ι) (Fin 4 → ι) Q :=
  Matrix.of fun p w => L p ((Fin.appendEquiv (α := ι) 2 2).symm w)

theorem tensor_pow_four_append (y : ι → Q) (u : (Fin 2 → ι) × (Fin 2 → ι)) :
    tensorPower 4 y (Fin.appendEquiv (α := ι) 2 2 u) = toTensor2 (tensorPower 2 y) (tensorPower 2 y) u := by
  have h := Fin.prod_univ_add (a := 2) (b := 2) fun s => y (Fin.append u.1 u.2 s)
  simp only [Fin.append_left, Fin.append_right] at h
  exact h

theorem quartic_mulVec_eq_diagonal_addition [Fintype ι] (L : BiquadraticMatrix ι) (y : ι → Q) : quarticDuplicationMatrix L *ᵥ tensorPower 4 y = extendedGroupLaw L y y := by
  funext p
  show ∑ w : Fin (2 + 2) → ι, L p ((Fin.appendEquiv (α := ι) 2 2).symm w) * tensorPower 4 y w =
    ∑ u, L p u * toTensor2 (tensorPower 2 y) (tensorPower 2 y) u
  symm
  refine Fintype.sum_equiv (Fin.appendEquiv (α := ι) 2 2) _ _ fun u => ?_
  rw [Equiv.symm_apply_apply, tensor_pow_four_append]

theorem has_canonical_height_and_height_le (slot_degree_growth_bounds : TowerGrowthBounds) (hk : ProjectiveHeightLaws) (size2 : LocalToGlobalHeightBound) (bound_of_combined_polynomial_families : LocalHomogeneousMapBounds) (quadratic_limit_of_bounded_defect : ApproximateParallelogramLimit) {T : Type} [Fintype ι] [AddCommGroup T]
    {R β : ℕ} (x : T → ι → Q) (L : BiquadraticMatrix ι) (G : Matrix (Fin β → ι) (Fin β → ι) Q)
    (hR : Fintype.card ι + β + 5 ≤ R) (hGenericPoints : ProjectiveAdditionLaw x L) (cut : ∀ y ≠ 0, G *ᵥ tensorPower β y = 0 ↔ ∃ a, NonzeroScalarProportional y (x a)) :
    HasCanonicalHeight (ht ∘ x) ∧ ∀ a, ht (x a) ≤ canonicalHeight3 (ht ∘ x) a + slotDegree 3 R * (ht (co L G) + 1) := by
  have hLawNeZero : ∀ a b, extendedGroupLaw L (x a) (x b) ≠ 0 := fun a b => ne_zero_of_proportional (hGenericPoints.add a b) (tensor_ne_zero2 (hGenericPoints.ne _) (hGenericPoints.ne _))
  have hHeightAdd : ∀ a b, ht (extendedGroupLaw L (x a) (x b)) = ht (x (a + b)) + ht (x (a - b)) := fun a b =>
    ((hk (ι × ι) ι (extendedGroupLaw L (x a) (x b)) (x a)).2.1 _ (hGenericPoints.add a b)).trans
      ((hk ι ι (x (a + b)) (x (a - b))).2.2.2.1 (hGenericPoints.ne _) (hGenericPoints.ne _))
  have hH : 0 ≤ ht (co L G) := (hk _ ι (co L G) 0).1
  have hL : ht (fun p : (ι × ι) × ((Fin 2 → ι) × (Fin 2 → ι)) => L p.1 p.2) ≤ ht (co L G) :=
    (hk _ _ (co L G) (fun p : (ι × ι) × ((Fin 2 → ι) × (Fin 2 → ι)) => L p.1 p.2)).2.2.2.2.2.1 fun p =>
      Or.inr ⟨some (Sum.inl p), 1, IsOfFinOrder.one, (one_mul _).symm⟩
  have hF : ht (co (quarticDuplicationMatrix L) G) ≤ ht (co L G) :=
    (hk _ _ (co L G) (co (quarticDuplicationMatrix L) G)).2.2.2.2.2.1 fun p => Or.inr (by
      rcases p with _ | p | p
      · exact ⟨none, 1, IsOfFinOrder.one, (one_mul _).symm⟩
      · exact ⟨some (Sum.inl (p.1, (Fin.appendEquiv (α := ι) 2 2).symm p.2)), 1, IsOfFinOrder.one, (one_mul _).symm⟩
      · exact ⟨some (Sum.inr p), 1, IsOfFinOrder.one, (one_mul _).symm⟩)
  have hSlotTwoLarge : R + 65536 ≤ slotDegree 2 R := slot_degree_growth_bounds.2.1 2 R
  have hSlotThreeGe : 10 * slotDegree 2 R ≤ slotDegree 3 R :=
    (ten_mul_le_power_tower_factorial (slotDegree 2 R) (le_trans (by omega) hSlotTwoLarge)).trans (slot_degree_growth_bounds.2.2.1 2 R (slotDegree 2 R) le_rfl)
  obtain ⟨Δ, hΔ, -, hDeltaBound⟩ := bound_of_combined_polynomial_families ι (ι × ι) (Fin β → ι) R 4 β (quarticDuplicationMatrix L) G (by omega) (by
    intro y h1 h2
    by_contra hy
    obtain ⟨a, c, hc, rfl⟩ := (cut y hy).1 h1
    rw [tensor_pow_smul, Matrix.mulVec_smul, quartic_mulVec_eq_diagonal_addition] at h2
    exact smul_ne_zero (pow_ne_zero 4 hc) (hLawNeZero a a) h2)
  have hCoNeZero : co (quarticDuplicationMatrix L) G ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have hHeightBound : ∀ a, (4 : ℕ) * ht (x a) ≤ Real.log (slotDegree 2 R : ℕ) + (slotDegree 2 R : ℕ) * ht (co (quarticDuplicationMatrix L) G) +
      ht (quarticDuplicationMatrix L *ᵥ tensorPower 4 (x a)) := fun a =>
    size2 _ _ _ (x a) (co (quarticDuplicationMatrix L) G) (quarticDuplicationMatrix L *ᵥ tensorPower 4 (x a)) Δ 4 (slotDegree 2 R) (slotDegree 2 R) hΔ hCoNeZero
      (by rw [quartic_mulVec_eq_diagonal_addition]; exact hLawNeZero a a) (lt_of_lt_of_le (by omega) hSlotTwoLarge) fun v =>
        (hDeltaBound v).2 (x a) (hGenericPoints.ne a) ((cut (x a) (hGenericPoints.ne a)).2 ⟨a, 1, one_ne_zero, (one_smul _ _).symm⟩)
  have hLawHeightLe : ∀ a b, ht (extendedGroupLaw L (x a) (x b)) ≤ ht (co L G) + (2 * ht (x a) + 2 * ht (x b)) + 4 * (R : ℝ) := by
    intro a b
    have h1 := (hk _ (ι × ι) (toTensor2 (tensorPower 2 (x a)) (tensorPower 2 (x b))) 0).2.2.2.2.2.2.2 L
    have h2 := (hk _ _ (tensorPower 2 (x a)) (tensorPower 2 (x b))).2.2.2.1 (tensor_pow_ne_zero (hGenericPoints.ne a) 2) (tensor_pow_ne_zero (hGenericPoints.ne b) 2)
    have h3 := (hk ι ι (x a) 0).2.2.2.2.1 2
    have h4 := (hk ι ι (x b) 0).2.2.2.2.1 2
    have h5 : Real.log (Fintype.card ((Fin 2 → ι) × (Fin 2 → ι)) : ℕ) ≤ 4 * (R : ℝ) := by
      have hCardPairs : Fintype.card ((Fin 2 → ι) × (Fin 2 → ι)) = Fintype.card ι ^ 4 := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        ring
      have h7 : (Fintype.card ι : ℝ) ≤ R := by exact_mod_cast (by omega : Fintype.card ι ≤ R)
      have hLogCardLe := Real.log_le_self (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
      rw [hCardPairs, Nat.cast_pow, Real.log_pow]
      push_cast
      linarith
    rw [h2, h3, h4] at h1
    push_cast at h1
    have hHeightUnfold : ht (extendedGroupLaw L (x a) (x b)) = ht (L *ᵥ toTensor2 (tensorPower 2 (x a)) (tensorPower 2 (x b))) := rfl
    linarith
  generalize slotDegree 3 R = bigConstant at hSlotThreeGe ⊢
  generalize slotDegree 2 R = t at hSlotTwoLarge hSlotThreeGe hHeightBound
  have hRLeT : (R : ℝ) + 65536 ≤ t := by exact_mod_cast hSlotTwoLarge
  have hTenTLe : 10 * (t : ℝ) ≤ bigConstant := by exact_mod_cast hSlotThreeGe
  have hRNonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hLogTLe := Real.log_le_self (Nat.cast_nonneg (α := ℝ) t)
  have htF : (t : ℝ) * ht (co (quarticDuplicationMatrix L) G) ≤ t * ht (co L G) := mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg t)
  have hHtLeMul : ht (co L G) ≤ (t : ℝ) * ht (co L G) := le_mul_of_one_le_left hH (by linarith)
  have hHeightMulLe : 10 * (t : ℝ) * (ht (co L G) + 1) ≤ bigConstant * (ht (co L G) + 1) :=
    mul_le_mul_of_nonneg_right hTenTLe (by linarith)
  generalize ht (co L G) = H at hH hLawHeightLe htF hHtLeMul hHeightMulLe ⊢
  have hA : ∀ a b, ht (x (a + b)) + ht (x (a - b)) ≤ 2 * ht (x a) + 2 * ht (x b) + 4 * (t * H + t) := by
    intro a b
    have h1 := hLawHeightLe a b
    rw [hHeightAdd] at h1
    linarith
  have hB0 : ∀ a, 4 * ht (x a) ≤ (t * H + t) + ht (x (a + a)) + ht (x 0) := by
    intro a
    have h1 := hHeightBound a
    rw [quartic_mulVec_eq_diagonal_addition, hHeightAdd, sub_self] at h1
    push_cast at h1
    linarith
  have hHtX0Le : 2 * ht (x 0) ≤ t * H + t := by
    have h1 := hB0 0
    rw [add_zero] at h1
    linarith
  have hB : ∀ a b, 2 * ht (x a) + 2 * ht (x b) ≤ ht (x (a + b)) + ht (x (a - b)) + 4 * (t * H + t) := by
    intro a b
    have h1 := hA (a + b) (a - b)
    have e1 : a + b + (a - b) = a + a := by abel
    have e2 : a + b - (a - b) = b + b := by abel
    rw [e1, e2] at h1
    have h2 := hB0 a
    have h3 := hB0 b
    linarith
  have hneg : ∀ a b : T, a + -b = a - b ∧ a - -b = a + b := fun a b => ⟨by abel, by abel⟩
  obtain ⟨kBound, hBoundSpec⟩ := quadratic_limit_of_bounded_defect T (ht ∘ x) (4 * (t * H + t)) (fun a => (hk ι ι (x a) 0).1) (by
    intro a b
    have h1 := hA a b
    have h2 := hB a b
    have h3 := hA a (-b)
    have h4 := hB a (-b)
    rw [(hneg a b).1, (hneg a b).2] at h3 h4
    simp only [Function.comp_apply]
    rw [abs_le]
    constructor <;> linarith)
  refine ⟨kBound, fun a => ?_⟩
  have h1 := (abs_le.1 (hBoundSpec a)).2
  simp only [Function.comp_apply] at h1
  have h2 := hB 0 a
  have h3 := hA 0 (-a)
  rw [(hneg 0 a).1, (hneg 0 a).2] at h3
  linarith

end CanonicalHeights2.P.QuarticDuplication2

theorem CanonicalHeights2.P.height_comparison_of_addition_law (slot_degree_growth_bounds : CanonicalHeights2.TowerGrowthBounds) (hk : CanonicalHeights2.ProjectiveHeightLaws) (size2 : CanonicalHeights2.LocalToGlobalHeightBound) (bound_of_combined_polynomial_families : CanonicalHeights2.LocalHomogeneousMapBounds) (quadratic_limit_of_bounded_defect : CanonicalHeights2.ApproximateParallelogramLimit) : CanonicalHeights2.CanonicalHeightComparison := by
  intro ι T D _ _ _ k R β x ξ τ m L G e
  exact CanonicalHeights2.P.QuarticDuplication2.has_canonical_height_and_height_le slot_degree_growth_bounds hk size2 bound_of_combined_polynomial_families quadratic_limit_of_bounded_defect x L G m.le.1 e.ResidueVector e.cut
