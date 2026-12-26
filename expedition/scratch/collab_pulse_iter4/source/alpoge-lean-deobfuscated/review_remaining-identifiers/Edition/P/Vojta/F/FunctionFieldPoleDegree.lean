/- Reading edition
Establishes arithmetic bounds for pole degree, identifies it with the extension degree for
nonconstant functions, and characterizes bounds using effective divisors.
-/

import P.Vojta.P.PoleDegreeOfPrincipalDivisors

noncomputable section
namespace ArithmeticCore.Vojta.PoleDegree
open ValuedFunctionFields
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (L : FunctionFieldInputs)
include L

theorem pole_degree_const (c : k) : functionDegree k (algebraMap k K c) = 0 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, functionDegree_zero]
  · have hf : algebraMap k K c ≠ 0 := (map_ne_zero _).mpr hc
    have h := functionDegree_eq_sum_poles L hf ∅ (fun P hP => absurd (L.valZero k K P c hc) hP)
    rw [Finset.sum_empty] at h
    exact_mod_cast h

theorem pole_degree_add_le (f g : K) : functionDegree k (f + g) ≤ functionDegree k f + functionDegree k g := by
  by_cases hf : f = 0
  · simp [hf, functionDegree_zero]
  by_cases hg : g = 0
  · simp [hg, functionDegree_zero]
  by_cases hfg : f + g = 0
  · rw [hfg, functionDegree_zero]; exact Nat.zero_le _
  let s := (ValuedFunctionFields.principalDivisor k f).support ∪ (ValuedFunctionFields.principalDivisor k g).support ∪
    (ValuedFunctionFields.principalDivisor k (f + g)).support
  have hs1 : ∀ P : Place5 k K, P.order3 f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (mem_support_principal_of_ord_ne_zero L hf h))
  have hgSupport2 : ∀ P : Place5 k K, P.order3 g ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_support_principal_of_ord_ne_zero L hg h))
  have hSumSupport : ∀ P : Place5 k K, P.order3 (f + g) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (mem_support_principal_of_ord_ne_zero L hfg h)
  zify
  rw [functionDegree_eq_sum_poles L hfg s hSumSupport, functionDegree_eq_sum_poles L hf s hs1, functionDegree_eq_sum_poles L hg s hgSupport2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ => ?_
  have h := L.dualSpan k K P (min (P.order3 f) (P.order3 g)) f g (Or.inr (min_le_left _ _))
    (Or.inr (min_le_right _ _))
  rcases h with h | h
  · exact absurd h hfg
  simp only [max_def, min_def] at h ⊢; split_ifs at h ⊢ <;> omega

theorem pole_degree_mul_le (f g : K) : functionDegree k (f * g) ≤ functionDegree k f + functionDegree k g := by
  by_cases hf : f = 0
  · simp [hf, functionDegree_zero]
  by_cases hg : g = 0
  · simp [hg, functionDegree_zero]
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  let s := (ValuedFunctionFields.principalDivisor k f).support ∪ (ValuedFunctionFields.principalDivisor k g).support ∪
    (ValuedFunctionFields.principalDivisor k (f * g)).support
  have hs1 : ∀ P : Place5 k K, P.order3 f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (mem_support_principal_of_ord_ne_zero L hf h))
  have hgSupport2 : ∀ P : Place5 k K, P.order3 g ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_support_principal_of_ord_ne_zero L hg h))
  have hSumSupport : ∀ P : Place5 k K, P.order3 (f * g) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (mem_support_principal_of_ord_ne_zero L hfg h)
  zify
  rw [functionDegree_eq_sum_poles L hfg s hSumSupport, functionDegree_eq_sum_poles L hf s hs1, functionDegree_eq_sum_poles L hg s hgSupport2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [L.existence3 k K P f g hf hg]
  simp only [max_def]; split_ifs <;> omega

theorem pole_degree_inv (f : K) : functionDegree k f⁻¹ = functionDegree k f := by
  by_cases hf : f = 0
  · rw [hf, inv_zero]
  let s := (ValuedFunctionFields.principalDivisor k f).support
  have hs : ∀ P : Place5 k K, P.order3 f ≠ 0 → P ∈ s := fun P h => mem_support_principal_of_ord_ne_zero L hf h
  have hs' : ∀ P : Place5 k K, P.order3 f⁻¹ ≠ 0 → P ∈ s := fun P h =>
    hs P (by rw [ord_inv2 L hf] at h; omega)
  zify
  rw [functionDegree_eq_sum_poles L (inv_ne_zero hf) s hs', functionDegree_eq_sum_poles L hf s hs, ← sum_zeros_eq_sum_poles L hf s hs]
  exact Finset.sum_congr rfl fun P _ => by rw [ord_inv2 L hf, neg_neg]

theorem pole_degree_eq_finrank_and_pos (f : K) (hc : ∀ c, f ≠ algebraMap k K c) :
    functionDegree k f = Module.finrank (IntermediateField.adjoin k {f}) K ∧ 0 < functionDegree k f := by
  obtain ⟨hfin, h⟩ := L.poleDegree k K f hc
  have he : functionDegree k f = Module.finrank (IntermediateField.adjoin k {f}) K := by
    unfold functionDegree; rw [h]; simp
  refine ⟨he, ?_⟩
  rw [he]
  exact Module.finrank_pos

theorem zeros_poles_finite_card_le (f : K) (hf : f ≠ 0) : {P : Place5 k K | P.OrderAtLeast3 1 f}.Finite ∧
    {P : Place5 k K | P.OrderAtLeast3 1 f}.ncard ≤ functionDegree k f ∧ {P : Place5 k K | ¬P.OrderAtLeast3 0 f}.Finite ∧
    {P : Place5 k K | ¬P.OrderAtLeast3 0 f}.ncard ≤ functionDegree k f := by
  let s := (ValuedFunctionFields.principalDivisor k f).support
  have hs : ∀ P : Place5 k K, P.order3 f ≠ 0 → P ∈ s := fun P h => mem_support_principal_of_ord_ne_zero L hf h
  have e1 : {P : Place5 k K | P.OrderAtLeast3 1 f} = ↑(s.filter fun P => 1 ≤ P.order3 f) := by
    ext P
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Place5.OrderAtLeast3]
    constructor
    · rintro (h | h)
      · exact absurd h hf
      exact ⟨hs P (by omega), h⟩
    · rintro ⟨_, h⟩; exact Or.inr h
  have e2 : {P : Place5 k K | ¬P.OrderAtLeast3 0 f} = ↑(s.filter fun P => P.order3 f < 0) := by
    ext P
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Place5.OrderAtLeast3, not_or, not_le]
    constructor
    · rintro ⟨_, h⟩; exact ⟨hs P (by omega), h⟩
    · rintro ⟨_, h⟩; exact ⟨hf, h⟩
  have c1 : (((s.filter fun P => 1 ≤ P.order3 f).card : ℕ) : ℤ) ≤ functionDegree k f := by
    rw [functionDegree_eq_sum_poles L hf s hs, ← sum_zeros_eq_sum_poles L hf s hs]
    calc (((s.filter fun P => 1 ≤ P.order3 f).card : ℕ) : ℤ)
        = ∑ P ∈ s.filter (fun P => 1 ≤ P.order3 f), (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ s.filter (fun P => 1 ≤ P.order3 f), max 0 (P.order3 f) :=
          Finset.sum_le_sum fun P hP => le_max_of_le_right (Finset.mem_filter.mp hP).2
      _ ≤ ∑ P ∈ s, max 0 (P.order3 f) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => le_max_left _ _
  have c2 : (((s.filter fun P => P.order3 f < 0).card : ℕ) : ℤ) ≤ functionDegree k f := by
    rw [functionDegree_eq_sum_poles L hf s hs]
    calc (((s.filter fun P => P.order3 f < 0).card : ℕ) : ℤ)
        = ∑ P ∈ s.filter (fun P => P.order3 f < 0), (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ s.filter (fun P => P.order3 f < 0), max 0 (-P.order3 f) :=
          Finset.sum_le_sum fun P hP => le_max_of_le_right (by
            have := (Finset.mem_filter.mp hP).2; omega)
      _ ≤ ∑ P ∈ s, max 0 (-P.order3 f) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => le_max_left _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; exact Finset.finite_toSet _
  · rw [e1, Set.ncard_coe_finset]; exact_mod_cast c1
  · rw [e2]; exact Finset.finite_toSet _
  · rw [e2, Set.ncard_coe_finset]; exact_mod_cast c2

theorem order_nat_abs_le_pole_degree (f : K) (P : Place5 k K) : (P.order3 f).natAbs ≤ functionDegree k f := by
  by_cases hf : f = 0
  · rw [hf, ord_zero]; simp
  let s := (ValuedFunctionFields.principalDivisor k f).support
  have hs : ∀ P : Place5 k K, P.order3 f ≠ 0 → P ∈ s := fun P h => mem_support_principal_of_ord_ne_zero L hf h
  by_cases h0 : P.order3 f = 0
  · rw [h0]; simp
  have hP := hs P h0
  have a1 : max 0 (P.order3 f) ≤ (functionDegree k f : ℤ) := by
    rw [functionDegree_eq_sum_poles L hf s hs, ← sum_zeros_eq_sum_poles L hf s hs]
    exact Finset.single_le_sum (f := fun P : Place5 k K => max 0 (P.order3 f))
      (fun _ _ => le_max_left _ _) hP
  have a2 : max 0 (-P.order3 f) ≤ (functionDegree k f : ℤ) := by
    rw [functionDegree_eq_sum_poles L hf s hs]
    exact Finset.single_le_sum (f := fun P : Place5 k K => max 0 (-P.order3 f))
      (fun _ _ => le_max_left _ _) hP
  have a3 := le_max_right 0 (P.order3 f)
  have hMaxRight := le_max_right 0 (-P.order3 f)
  omega

theorem pole_degree_le_iff_exists_divisor (f : K) (e : ℕ) :
    functionDegree k f ≤ e ↔ ∃ E : Divisor2 k K, 0 ≤ E ∧ E.indexWeight ≤ e ∧ f ∈ riemannRochSpace2 k E := by
  by_cases hf : f = 0
  · subst hf
    refine ⟨fun _ => ⟨0, le_rfl, ?_, Submodule.zero_mem _⟩, fun _ => by
      rw [functionDegree_zero]; exact Nat.zero_le _⟩
    simp [Divisor2.indexWeight]
  constructor
  · intro h
    refine ⟨(ValuedFunctionFields.principalDivisor k f).mapRange (fun n => max 0 (-n)) (by simp), ?_, ?_, ?_⟩
    · rw [Finsupp.le_def]; intro P; simp
    · have : Divisor2.indexWeight ((ValuedFunctionFields.principalDivisor k f).mapRange (fun n => max 0 (-n)) (by simp)) =
          (ValuedFunctionFields.principalDivisor k f).poleDegree := by
        unfold Divisor2.indexWeight Divisor2.poleDegree
        rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
      rw [this, ← functionDegree_eq_poleDeg]; exact_mod_cast h
    · rw [L.spaceMono k K]; intro P
      right
      rw [Finsupp.mapRange_apply, divisor_apply2 L hf]
      simp only [max_def]; split_ifs <;> omega
  · rintro ⟨E, hE, hd, hm⟩
    rw [L.spaceMono k K] at hm
    have hENonneg : ∀ P, 0 ≤ E P := fun P => by simpa using Finsupp.le_def.mp hE P
    let s := (ValuedFunctionFields.principalDivisor k f).support ∪ E.support
    have hs : ∀ P : Place5 k K, P.order3 f ≠ 0 → P ∈ s := fun P h =>
      Finset.mem_union_left _ (mem_support_principal_of_ord_ne_zero L hf h)
    have h1 : (functionDegree k f : ℤ) ≤ E.indexWeight := by
      rw [functionDegree_eq_sum_poles L hf s hs, degree_eq_sum_of_support_subset3 E s Finset.subset_union_right]
      refine Finset.sum_le_sum fun P _ => ?_
      rcases hm P with h | h
      · exact absurd h hf
      have := hENonneg P
      simp only [max_def]; split_ifs <;> omega
    exact_mod_cast h1.trans hd

end ArithmeticCore.Vojta.PoleDegree
