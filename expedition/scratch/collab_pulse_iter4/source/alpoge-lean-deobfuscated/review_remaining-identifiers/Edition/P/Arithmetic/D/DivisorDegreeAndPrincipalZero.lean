/- Reading edition
Expresses a divisor's degree as the pole degree of its negation minus its own pole degree,
then proves the step that principal divisors have degree zero, splitting off constant
functions.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

theorem Divisor2.degree_eq_neg_poleDegree_sub {k F : Type} [Field k] [Field F] [Algebra k F] (D : Divisor2 k F) :
    D.indexWeight = (-D).poleDegree - D.poleDegree := by
  unfold Divisor2.indexWeight Divisor2.poleDegree
  rw [Finsupp.sum_neg_index (fun _ => by simp)]
  unfold Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro P _
  rcases le_total 0 (D P) with h | h
  · simp only [neg_neg]
    rw [max_eq_right h, max_eq_left (by omega)]; ring
  · simp only [neg_neg]
    rw [max_eq_left h, max_eq_right (by omega)]; ring

theorem principal_degree_zero_step : PrincipalDegreeZeroStep := by
  intro hFirst hFibreInterp hM hA hC hR k F _ _ _ _ a ha
  by_cases hcst : ∃ c : k, a = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hcst
    have hc : c ≠ 0 := by rintro rfl; simp at ha
    have h0 : principalDivisor k (algebraMap k F c) = 0 := by
      ext P
      rw [principal_divisor_apply2 hFibreInterp ha, hC k F P c hc]
      rfl
    rw [h0]
    rfl
  push_neg at hcst
  have hinv : ∀ c : k, a⁻¹ ≠ algebraMap k F c := by
    intro c hc
    apply hcst c⁻¹
    rw [map_inv₀, ← hc, inv_inv]
  have hneg : principalDivisor k a⁻¹ = -principalDivisor k a := by
    ext P
    rw [principal_divisor_apply2 hFibreInterp (inv_ne_zero ha), Finsupp.neg_apply, principal_divisor_apply2 hFibreInterp ha, P.valuation_order_inv hM ha]
  have hadj : IntermediateField.adjoin k {a⁻¹} = IntermediateField.adjoin k {a} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact inv_mem (IntermediateField.mem_adjoin_simple_self k a)
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      have := inv_mem (IntermediateField.mem_adjoin_simple_self k a⁻¹)
      rwa [inv_inv] at this
  rw [Divisor2.degree_eq_neg_poleDegree_sub, ← hneg, (hFirst k F a⁻¹ hinv).2, (hFirst k F a hcst).2, hadj]
  ring

end ArithmeticCore.ValuedFunctionFields
