/- Reading edition
Proves the model points statement from the library hypotheses, first deriving algebraic
closedness of the constant field from the curve function field structure and then arguing
about subspaces of sections.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.P.PlaceOrderSubmodules

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair

open Module
open scoped Classical

theorem model_points_statement_of_axioms : RelativeHeightBoundsOfCurveFacts := by
  intro hL k F _ _ _ _ U E E₀ hU hdim
  have : IsAlgClosed k := IsCurveFunctionField.isAlgClosed2 (k := k) (F := F)
  have hbot : ¬ U ≤ ⊥ := by
    intro h
    rw [le_bot_iff] at h
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨s', hsPrimeMem2, hsPrimeProp, hsPrimeLimit⟩ := PlaceOrders2.exists_section_outside_with_prescribed_orders hL hU E.support ⊥ hbot
  rw [Submodule.mem_bot] at hsPrimeProp
  have hTfin : {P : Place5 k F | P.order3 s' ≠ -E P}.Finite := by
    apply ((hL.finiteSupport2 k F s' hsPrimeProp).union E.support.finite_toSet).subset
    intro P hP
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
      not_not] at h hP
    exact hP (by rw [h.1, h.2, neg_zero])
  have hUNotSpan : ¬ U ≤ Submodule.span k {s'} := by
    intro h
    have h1 := Submodule.finrank_mono h
    rw [finrank_span_singleton hsPrimeProp] at h1
    omega
  obtain ⟨s₀, hsZeroMem, hs₀s, hsZeroLimit⟩ := PlaceOrders2.exists_section_outside_with_prescribed_orders hL hU hTfin.toFinset _ hUNotSpan
  have hsZeroNe : s₀ ≠ 0 := fun h => hs₀s (h ▸ Submodule.zero_mem _)
  obtain ⟨f, hf⟩ : ∃ f, f = s₀ / s' := ⟨_, rfl⟩
  have hnc : ∀ c : k, f ≠ algebraMap k F c := by
    intro c hc
    apply hs₀s
    have hsZeroSmul : s₀ = c • s' := by rw [Algebra.smul_def, ← hc, hf, div_mul_cancel₀ _ hsPrimeProp]
    rw [hsZeroSmul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self s')
  obtain ⟨D, hD⟩ := hL.valMul2 k F f hnc
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Frame k F, Φ.D = D := ⟨⟨f, D, hD⟩, rfl⟩
  obtain ⟨c, -, hc⟩ := (Set.infinite_univ (α := k)).exists_notMem_finset
    ((E.support ∪ E₀.support ∪ Φ.K.support).image fun P => P.val f)
  obtain ⟨s, hs⟩ : ∃ s, s = s₀ - c • s' := ⟨_, rfl⟩
  have hfSubNe : f - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have hss : s = s' * (f - algebraMap k F c) := by
    rw [hs, hf, Algebra.smul_def]
    field_simp
  have hs0 : s ≠ 0 := by
    rw [hss]
    exact mul_ne_zero hsPrimeProp hfSubNe
  have hPlaceCases : ∀ P : Place5 k F, P.order3 s + E P = 0 ∨
      (P.order3 s + E P = 1 ∧ E P = 0 ∧ E₀ P = 0 ∧ P.order3 s' = 0) := by
    intro P
    have hUpperTail : P.OrderAtLeast3 (-E P) s' := (hL.spaceMono k F E s').1 (hU.1 hsPrimeMem2) P
    have hsUpperTail : P.OrderAtLeast3 (-E P) s₀ := (hL.spaceMono k F E s₀).1 (hU.1 hsZeroMem) P
    by_cases hT : P.order3 s' = -E P
    · have hinv : P.OrderAtLeast3 (E P) s'⁻¹ :=
        Or.inr (by rw [P.valuation_order_inv hL.existence3 hsPrimeProp, hT, neg_neg])
      have hfge : P.OrderAtLeast3 0 f := by
        have h := P.bounded_mul67 hL.existence3 hsUpperTail hinv
        rw [hf, div_eq_mul_inv]
        simpa using h
      have hValSplit : P.order3 s = -E P + P.order3 (f - algebraMap k F c) := by
        rw [hss, hL.existence3 k F P _ _ hsPrimeProp hfSubNe, hT]
      by_cases hEq76 : P.val f = c
      · right
        have hnot : P ∉ E.support ∪ E₀.support ∪ Φ.K.support :=
          fun hm => hc (Finset.mem_image.mpr ⟨P, hm, hEq76⟩)
        simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
        obtain ⟨⟨hE, hEZero⟩, hK⟩ := hnot
        have h1 : 1 ≤ P.order3 (f - algebraMap k F c) := by
          rcases P.sub_val_upperTail hL.valMul hfge with h | h
          · rw [hEq76] at h
            exact absurd h hfSubNe
          · rwa [hEq76] at h
        have hD1 : Φ.D (f - algebraMap k F c) = 1 := by
          rw [hΦ, map_sub, hD, Derivation.map_algebraMap, sub_zero]
        have h2 := PlaceOrders2.order_eq_one_of_frame hL Φ P hfSubNe hD1 h1 hK
        exact ⟨by omega, hE, hEZero, by omega⟩
      · left
        have hsplit : f - algebraMap k F c =
            algebraMap k F (P.val f - c) + (f - algebraMap k F (P.val f)) := by
          rw [map_sub]
          ring
        have hValSubNe : P.val f - c ≠ 0 := sub_ne_zero.mpr hEq76
        have h2 := (PlaceOrders2.order_add_of_higher hL P (n := 0) ((map_ne_zero _).mpr hValSubNe)
          (hL.valZero k F P _ hValSubNe) (by simpa using P.sub_val_upperTail hL.valMul hfge)).2
        rw [← hsplit] at h2
        omega
    · left
      have hP : P ∈ hTfin.toFinset := by simpa using hT
      have h0 := hsZeroLimit P hP
      have h' : P.OrderAtLeast3 (-E P + 1) s' := by
        rcases hUpperTail with h | h
        · exact absurd h hsPrimeProp
        · exact Or.inr (by omega)
      have hgt : P.OrderAtLeast3 (-E P + 1) (-(c • s')) := by
        apply P.bounded_neg7 hL.existence3
        rw [Algebra.smul_def]
        simpa using P.bounded_mul67 hL.existence3 (P.ordGe_zero_algebraMap hL.valZero c) h'
      have h2 := (PlaceOrders2.order_add_of_higher hL P hsZeroNe h0 hgt).2
      rw [hs, sub_eq_add_neg, h2]
      omega
  have hBetweenEq : ∀ P, principalDivisor k s P = P.order3 s := principal_divisor_apply2 hL.finiteSupport2 hs0
  refine ⟨s, ?_, s', hsPrimeMem2, (principalDivisor k s + E).support, hs0, hsPrimeProp, ?_, ?_⟩
  · rw [hs]
    exact U.sub_mem hsZeroMem (U.smul_mem c hsPrimeMem2)
  · have hWeightEq : (principalDivisor k s + E).indexWeight = E.indexWeight := by
      rw [Divisor2.degree_add3, hL.gluingBound k F s hs0, zero_add]
    rw [← hWeightEq, Divisor2.indexWeight, Finsupp.sum, Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, hBetweenEq] at hP
    simp only [Pi.add_apply, hBetweenEq]
    rcases hPlaceCases P with h | h
    · exact absurd h hP
    · exact h.1.symm
  · intro P hP
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, hBetweenEq] at hP
    rcases hPlaceCases P with h | h
    · exact absurd h hP
    · exact ⟨h.2.2.1, by omega, h.2.2.2⟩

end ArithmeticCore.ValuedFunctionFields.Pair
