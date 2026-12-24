/- Reading edition
Applies the intermediate field box estimate to the descent argument with the explicit
constant 2 raised to twice the square of n + 2.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.S.SubspaceGrowthByFieldDescent

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.SubspaceGrowth.C
open IntermediateField Set Module Submodule Filter

theorem translate_zero_set_propagation2 (exists_intermediate_field_box_bound : UniformPoints2.C.IntermediateFieldBoxExtraction) (sum_option_split : UniformBounds2.BoxStabilityProperties) : UniformPoints2.C.DimensionGrowthBound := by
  intro k K _ _ _ _ fg g n e U τ hU _ g1 t0 hAnalytic h
  refine chain_of_normal sum_option_split (c := 2 ^ (2 * (n + 2) ^ 2)) (by positivity) t0 hAnalytic h (fun F _ _ _ _ d hdLe g e d0 => ?_) n k le_rfl g e 1 0 1 0 one_pos one_pos le_rfl
    ((sum_option_split k k K _ _).1 (by rw [pow_zero]; exact one_ne_zero)) (by simp) (fun i _ _ => ?_) fun z => (z rfl).elim
  · have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
    have f1 : UniformBounds2.FinitelyGeneratedExtension F K := by
      obtain ⟨s, hs⟩ := fg
      have : (⊤ : IntermediateField k K) ≤ (adjoin F (s : Set K)).restrictScalars k := hs.ge.trans (adjoin_le_iff.2 (subset_adjoin F _))
      exact ⟨s, eq_top_iff.2 fun x _ => this IntermediateField.mem_top⟩
    have f2 : (span F (U : Set K)).FG := by
      obtain ⟨s, rfl⟩ := hU
      exact ⟨s, (span_span_of_tower k F _).symm⟩
    obtain ⟨F', ne, g', j, hjPos, T, hTBound, j', hjPrimePos, N, cn, b, l⟩ := exists_intermediate_field_box_bound F K f1 g d e d0 _ f2 (UniformBounds2.BoxDimensionInduction.ratio_generation_mono g1 subset_span)
    have hjNe : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hjPos.ne'
    refine ⟨F', ne, g', j, hjPos, T / j, by positivity, ?_, j * j', Nat.mul_pos hjPos hjPrimePos, N, Nat.pos_of_ne_zero fun z => (Nat.mul_pos hTBound hjPrimePos).not_ge (l.trans_eq (by rw [z, mul_zero])), b, ?_⟩
    · rintro E q t _ i0 ⟨i, rfl⟩
      have a := cn E q t i (Nat.pos_of_mul_pos_left i0)
      rw [← pow_mul, span_pow_eq_span_submodule_pow, UniformBounds2.growthRate, span_span_of_tower] at a
      rw [Nat.cast_mul j, ← mul_assoc, div_mul_cancel₀ _ hjNe, UniformBounds2.growthRate, UniformBounds2.growthRate]
      exact_mod_cast a
    · rw [Nat.cast_mul j, ← mul_assoc, div_mul_cancel₀ _ hjNe]
      exact_mod_cast l.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
  · rw [Finset.Ico_self, Finset.prod_empty, one_mul, UniformBounds2.growthRate, span_eq]
end UniformPoints2.SubspaceGrowth.C
