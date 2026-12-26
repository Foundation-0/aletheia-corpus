/- Reading edition
Combines base hypotheses with a main estimate to prove a place-sum step for function-field
data. The exact conclusion depends on predicates defined elsewhere.
-/

import P.SurfaceInequalities.L.LocalDivisorSumIdentity

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

theorem local_count_reduction : LocalCountReduction := by
  intro ⟨hC, hA⟩ hBase L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL N u hN hu
  have := hx.closed
  have hm := hA.mean L Ω t ht
  obtain ⟨S, T, hS, hT, hST⟩ := hN.1
  have hu' : ∀ c, u ≠ algebraMap Ω F c := hu u (by simp)
  have h1 : (1 : F) ≠ u := fun h => hu' 1 (by simp [← h])
  have h0 : u ≠ 0 := by simpa using hu' 0
  obtain ⟨Q, hQSpec, hQBound⟩ := (hB.saturated_of_lift_base F y hy _ _ (hasNonzero_pair_one u).coe_ne_zero2).final_consequence _ _ hS.coe_ne_zero2
  obtain ⟨Q', hQAltSpec, hQAltBound⟩ := (hB.saturated_of_lift_base F y hy _ _ (hasNonzero_pair_one u).coe_ne_zero2).final_consequence _ _ hT.coe_ne_zero2
  let i₀ : ({1, u} : Finset F) := ⟨1, by simp⟩
  let i₁ : ({1, u} : Finset F) := ⟨u, by simp⟩
  have hi : (Finset.univ : Finset ({1, u} : Finset F)) = {i₀, i₁} := by
    ext ⟨s, hs⟩
    simpa only [i₀, i₁, Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] using hs
  have hIndexNe : i₀ ≠ i₁ := fun h => h1 (congrArg Subtype.val h)
  refine ((((Q ∪ Q').image fun z => z i₁ / z i₀).finite_toSet).union
    (((hBase Ω F).2.2 u hu).1.preimage (algebraMap L Ω).injective.injOn)).subset fun c hc => by_contra fun hn => hc ?_
  rw [Set.mem_union, not_or] at hn
  let w : ({1, u} : Finset F) → L := fun s => if s = i₀ then -c else 1
  have hw : ∀ z ∈ Q ∪ Q', w ⬝ᵥ z ≠ 0 := fun z hz h => by
    rw [dotProduct, hi, Finset.sum_pair hIndexNe] at h
    simp only [w, if_pos, if_neg hIndexNe.symm] at h
    refine hn.1 (Finset.mem_image.2 ⟨z, hz, div_eq_of_eq_mul (fun h' => ?_) (by linear_combination h)⟩)
    have : z = 0 := funext fun s => by
      rcases Finset.mem_insert.1 (hi ▸ Finset.mem_univ s) with rfl | hs
      · exact h'
      · rw [Finset.mem_singleton.1 hs]
        simpa [h'] using h
    simp [this, hQSpec, hQAltSpec] at hz
  have e : u - mapConstant Ω c = ∑ s : ({1, u} : Finset F), mapConstant Ω (w s) * (s : F) := by
    rw [hi, Finset.sum_pair hIndexNe]
    simp only [w, if_pos, if_neg hIndexNe.symm, i₀, i₁, mapConstant, map_neg, map_one]
    ring
  obtain ⟨a0, a1, a2⟩ := hQBound w (fun z hz => hw z (Finset.mem_union_left _ hz)) _ e
  obtain ⟨-, -, a3⟩ := hQAltBound w (fun z hz => hw z (Finset.mem_union_right _ hz)) _ e
  obtain ⟨s1, -, s2⟩ := (hBase Ω F).1 _ (hasNonzero_pair_one u)
  have key : ∀ P ∈ (principalDivisor Ω (u - mapConstant Ω c) + divisorOfFinset Ω {1, u}).support, P.order3 (u - mapConstant Ω c) = 1 ∧ divisorOfFinset Ω {1, u} P = 0 := by
    intro P hP
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, principal_divisor_apply2 hC.finiteSupport2 a0] at hP
    have hPEq20 := (P.upperTail_iff_of_ne_zero one_ne_zero).1 ((hC.spaceMono Ω F _ _).1 (s1 1 (by simp)) P)
    have hPAt := (P.upperTail_iff_of_ne_zero h0).1 ((hC.spaceMono Ω F _ _).1 (s1 u (by simp)) P)
    have hCoordCases : divisorOfFinset Ω {1, u} P = 0 ∨ P.order3 u = -divisorOfFinset Ω {1, u} P := by
      obtain ⟨s, hs, -, h⟩ := (s2 P).2
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact Or.inl (by simpa [P.order_one13 hC.existence3] using h)
      · exact Or.inr (Finset.mem_singleton.1 hs ▸ h)
    have hNotTwoLe : ¬2 ≤ P.order3 (u - mapConstant Ω c) := fun h => hn.2 ⟨P, h⟩
    rw [P.order_one13 hC.existence3] at hPEq20
    rcases lt_or_ge (P.order3 u) 0 with h | h
    · have : P.order3 (u - mapConstant Ω c) = P.order3 u := by
        rcases eq_or_ne (algebraMap L Ω c) 0 with h' | h'
        · simp [mapConstant, h']
        · rw [sub_eq_add_neg, P.order_add_eq_left_of_lt2 hC h0 (by rwa [P.order_neg10 hC.existence3, hC.valZero Ω F P _ h'])]
      omega
    · have := (P.upperTail_iff_of_ne_zero a0).1 (P.bounded_sub8 hC.existence3 hC.dualSpan (Or.inr h) (P.ordGe_zero_algebraMap hC.valZero _))
      omega
  have e1 : principalDivisor Ω (u - mapConstant Ω c) + divisorOfFinset Ω {1, u} = ∑ P ∈ (principalDivisor Ω (u - mapConstant Ω c) + divisorOfFinset Ω {1, u}).support, Finsupp.single P 1 :=
    (Finsupp.sum_single _).symm.trans (Finset.sum_congr rfl fun P hP => by
      simp [principal_divisor_apply2 hC.finiteSupport2 a0, key P hP])
  generalize (principalDivisor Ω (u - mapConstant Ω c) + divisorOfFinset Ω {1, u}).support = Z at key e1
  refine ⟨Z, ⟨a0, ⟨w, e⟩, e1⟩, fun P hP => ⟨(key P hP).1, (key P hP).2, fun b => ?_⟩, ?_⟩
  · have hPEq20 := (s2 P).1
    rw [(key P hP).2, eq_comm, neg_eq_zero] at hPEq20
    rw [(hL.cl _ (hasNonzero_pair_one u)).2, localizationAt, hi, hPEq20]
    simpa [i₀, i₁, P.val_one2 hC, P.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul (Or.inr (key P hP).1.ge)]
      using b.valuation_algebra_map_le_one12 c
  rw [show poleDivisor Ω (fun s : ({1, u} : Finset F) => (s : F)) = divisorOfFinset Ω {1, u} from rfl, e1, EquivariantFiltrationPair.sum_single_sum_eq] at a2 a3
  obtain ⟨d1, d2⟩ := hL.add _ _ (finsetDivisor K S) hN.1 (towerSubmodules_valClosure hT) fun V hV => by
    rw [divisorValue_add, hST V hV, budget_sub, div_mul_cancel₀ _ (budget_ne_zero _ _)]
  have hLeAt := (Inter.HasMeanValue.map_zero10 hm).le hm ⟨a1, rfl⟩ fun b => by
    rcases eq_or_ne (sectionGauge (fun s : ({1, u} : Finset F) => (s : F)) 1 b.1 (u - mapConstant Ω c)) 0 with h | h
    · rw [h, neg_log_zero]
    · exact neg_log_one ▸ neg_log_le_of_le (pos_iff_ne_zero.2 h)
        (csInf_le (OrderBot.bddBelow _) (e ▸ EquivariantFiltrationPair.exists_unit_scaling b (hasNonzero_pair_one u).coe_ne_zero2 w))
  have d3 : (0 : ℝ) ≤ (divisorOfFinset Ω S).indexWeight - (divisorOfFinset Ω T).indexWeight := by
    have := hN.2
    rw [hL.deg N hN.1] at this
    rw [← (hL.cl S hS).1, d1, (hL.cl T hT).1, Divisor2.degree_add3]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (genus2 Ω F)]
  have hDiffFormula : ∀ P, negativeFirstMoment L (fun s : S => (s : F)) t P =
      negativeFirstMoment L (fun s : T => (s : F)) t P - mean2 fun b => size2 (l N P b) := fun P => by
    have z := hL.size _ hN.1 P
    have z' := hL.size _ (towerSubmodules_valClosure hT) P
    simp only [negativeFirstMoment, ← (hL.cl S hS).2, ← (hL.cl T hT).2, d2]
    rw [← neg_add', add_comm, ← hm.linear2.add _ _ z.2 z'.2]
    exact congrArg (fun φ => -mean2 φ) (funext fun b => neg_log_mul (z.apply_pos b).ne' (z'.apply_pos b).ne')
  simp only [hDiffFormula, Finset.sum_sub_distrib] at a2
  have := mul_nonneg hLeAt d3
  rw [LinearlyEquivalent.scaledIntersection hB hST.toMvPolynomial3 LinearlyEquivalent.rfl, scaledIntersection, map_sub, LinearMap.sub_apply, mul_sub, finsetDivisor, finsetDivisor, finsetDivisor, a2, a3]
  unfold vectorDegree divisorOfFinset at *
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
