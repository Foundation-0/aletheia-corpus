/- Reading edition
Proves that a generator of a function field over its constant field yields a family of
places indexed by the projective line satisfying the admissible pairing condition
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem exists_rational_places_of_generator : ParameterWitnessOfInputs := by
  intro hC L K _ _ _ hK T hT
  have hNotConst : ∀ f : K, IntermediateField.adjoin L {f} = ⊤ → ∀ c, f ≠ algebraMap L K c := by
    rintro _ h c rfl
    obtain ⟨x, hx, -⟩ := hK.exists_transcendental5
    rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr (IntermediateField.algebraMap_mem _ c)] at h
    obtain ⟨d, rfl⟩ := IntermediateField.mem_bot.mp (h ▸ IntermediateField.mem_top (x := x))
    exact hx (isAlgebraic_algebraMap d)
  have one : ∀ f : K, IntermediateField.adjoin L {f} = ⊤ →
      ∃ P : Place5 L K, P.order3 f = -1 ∧ ∀ Q, Q ≠ P → 0 ≤ Q.order3 f := by
    intro f hf
    have hfNe : f ≠ 0 := fun h => hNotConst f hf 0 (by rw [h, map_zero])
    have h := (hC.poleDegree L K f (hNotConst f hf)).2
    rw [hf, IntermediateField.finrank_top, Divisor2.poleDegree, Finsupp.sum, Nat.cast_one] at h
    simp only [principal_divisor_apply2 hC.finiteSupport2 hfNe] at h
    obtain ⟨P, hP, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
    rw [← Finset.add_sum_erase _ _ hP] at h
    have h2 := Finset.sum_nonneg (s := (principalDivisor L f).support.erase P) fun Q _ => le_max_left 0 (-Q.order3 f)
    refine ⟨P, by omega, fun Q hQ => not_lt.mp fun h3 => ?_⟩
    have h4 := Finset.single_le_sum (s := (principalDivisor L f).support.erase P) (fun Q _ => le_max_left 0 (-Q.order3 f))
      (Finset.mem_erase.mpr ⟨hQ, Finsupp.mem_support_iff.mpr (principal_divisor_apply2 hC.finiteSupport2 hfNe Q ▸ h3.ne)⟩)
    omega
  have z : ∀ c, T - algebraMap L K c ≠ 0 := fun c => sub_ne_zero.mpr (hNotConst T hT c)
  have hTNe : T ≠ 0 := by simpa using z 0
  obtain ⟨I, hOneLeI, hAlphaLe⟩ := one T hT
  choose P p1 p2 using fun c => one (T - algebraMap L K c)⁻¹ (by
    rw [eq_top_iff, ← hT, IntermediateField.adjoin_simple_le_iff]
    simpa using add_mem (inv_mem (IntermediateField.mem_adjoin_simple_self L (T - algebraMap L K c)⁻¹))
      (IntermediateField.algebraMap_mem _ c))
  simp only [Place5.valuation_order_inv _ hC.existence3 (z _), neg_inj, neg_nonneg] at p1 p2
  have inf : ∀ c, I.order3 (T - algebraMap L K c) = -1 := fun c => by
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using hOneLeI
    · rw [sub_eq_add_neg, I.order_add_eq_left_of_lt2 hC hTNe, hOneLeI]
      rw [I.order_neg10 hC.existence3, hC.valZero _ _ I c hc, hOneLeI]
      norm_num
  have fin : ∀ l c, (P l).order3 (T - algebraMap L K c) = if l = c then 1 else 0 := fun l c => by
    split_ifs with h
    · exact h ▸ p1 l
    · have h1 := hC.valZero _ _ (P l) _ (sub_ne_zero.mpr h)
      rw [show T - algebraMap L K c = algebraMap L K (l - c) + (T - algebraMap L K l) by rw [map_sub]; ring,
        (P l).order_add_eq_left_of_lt2 hC ((map_ne_zero _).mpr (sub_ne_zero.mpr h)) (by rw [h1, p1]; norm_num), h1]
  have all : ∀ Q, Q ≠ I → ∃ l, Q = P l := fun Q hQ => ⟨Q.val T, not_not.mp fun h => by
    have h1 := (Q.sub_val_upperTail_one hC (.inr (hAlphaLe Q hQ))).resolve_left (z _)
    have h2 := p2 _ Q h
    omega⟩
  refine ⟨fun o => o.elim I P, ⟨?_, fun Q => ?_⟩, inf, fin, ?_⟩
  · rintro (_ | l) (_ | l') h
    · rfl
    · exact absurd ((inf l').symm.trans ((congrArg (Place5.order3 · _) h).trans (p1 l'))) (by norm_num)
    · exact absurd ((inf l).symm.trans ((congrArg (Place5.order3 · _) h.symm).trans (p1 l))) (by norm_num)
    · simpa using (fin l l').symm.trans ((congrArg (Place5.order3 · _) h).trans (p1 l'))
  · rcases eq_or_ne Q I with rfl | h
    · exact ⟨none, rfl⟩
    · obtain ⟨l, rfl⟩ := all Q h
      exact ⟨some l, rfl⟩
  · obtain ⟨D, hD⟩ := hC.valMul2 L K T (hNotConst T hT)
    have h := hC.degreeAdd L K ⟨T, D, hD⟩
    rw [show Frame.K ⟨T, D, hD⟩ = Finsupp.single I (-2) from Finsupp.ext fun Q => ?_, Divisor2.indexWeight,
      Finsupp.sum_single_index rfl] at h
    · omega
    rcases eq_or_ne Q I with rfl | h
    · rw [hC.valSub2 _ _ _ Q T⁻¹ (by rw [Q.valuation_order_inv hC.existence3 hTNe, hOneLeI, neg_neg]), Finsupp.single_eq_same]
      simp [D.leibniz_inv, hD, Q.order_neg10 hC.existence3, Q.valuation_order_inv hC.existence3 (pow_ne_zero 2 hTNe), Q.order_pow18 hC.existence3 hTNe, hOneLeI]
    · obtain ⟨l, rfl⟩ := all Q h
      rw [hC.valSub2 _ _ _ _ _ (p1 l), Finsupp.single_eq_of_ne h]
      simp [hD, Place5.order_one13 _ hC.existence3]

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
