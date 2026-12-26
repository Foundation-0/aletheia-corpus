/- Reading edition
Proves that an embedding of curve function fields and a transcendental element downstairs
yield a frame whose degree is at most the degree of the field over that element.
-/

import P.Arithmetic.C.CurveFieldReductionStatements
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Slope3

open Module IntermediateField
open scoped Classical

theorem frame_degree_descent : FrameDegreeDescentStep := by
  intro hStructure k F E _ _ _ _ _ _ _ j t ht
  have hC := hStructure.saturated_of_lift_base
  letI : Algebra F E := (j : F →+* E).toAlgebra
  have : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq (fun c => (j.commutes c).symm)
  have hFinDim : FiniteDimensional F E := by
    let L : IntermediateField k E := j.fieldRange
    have hL : L ≠ ⊥ := by
      intro hbot
      obtain ⟨x1, hx1, -⟩ := IsCurveFunctionField.exists_transcendental5 (k := k) (F := F)
      have hm : j x1 ∈ L := ⟨x1, rfl⟩
      rw [hbot] at hm
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hm
      have h1 : j x1 = j (algebraMap k F c) := by rw [j.commutes, hc]
      have h2 : x1 = algebraMap k F c := (RingHom.injective (j : F →+* E)) h1
      exact hx1 (h2 ▸ isAlgebraic_algebraMap c)
    obtain ⟨-, hfin⟩ := hC.auxB2 k E L hL
    let e : F ≃ₐ[k] L := AlgEquiv.ofInjectiveField j
    letI : Algebra F L := ((e : F ≃+* L) : F →+* L).toAlgebra
    have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq (fun f => rfl)
    have : Module.Finite F L := Module.Finite.of_surjective (Algebra.linearMap F L) e.surjective
    exact Module.Finite.trans L E
  have hM := hC.existence3
  have hA := hC.dualSpan
  have hK0 := hC.valZero
  have hCProp := hC.finiteSupport2
  have hV := hC.valMul
  have htNe : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have htNonconstant : ∀ c : k, t ≠ algebraMap k E c := fun c h => ht (h ▸ isAlgebraic_algebraMap c)
  have := hC.liftExt k F
  obtain ⟨P0, hP0⟩ := Infinite.exists_notMem_finset
    (((hCProp k E t htNe).toFinset).image (fun Q : Place5 k E => Q.le_ack_five_factorial_add F))
  have hreg : ∀ Q : Place5 k E, Q.le_ack_five_factorial_add F = P0 → Q.OrderAtLeast3 0 t := by
    intro Q hQ
    have h1 : Q.order3 t = 0 := by
      by_contra h2
      exact hP0 (Finset.mem_image.2 ⟨Q, (Set.Finite.mem_toFinset _).2 h2, hQ⟩)
    exact Or.inr h1.symm.le
  obtain ⟨S0, hS0, hsum⟩ := hC.regularExt k F E P0
  have hNonzero : ∑ Q ∈ S0, Q.ramificationIndex F ≠ 0 := by rw [hsum]; exact Module.finrank_pos.ne'
  obtain ⟨determinantIdx, hMem⟩ := Finset.nonempty_of_sum_ne_zero hNonzero
  have hPEq : determinantIdx.le_ack_five_factorial_add F = P0 := (hS0 determinantIdx).2 hMem
  set c := determinantIdx.val t with hcEq
  set t' := t - algebraMap k E c with htPrimeDef3
  have hTPrimeNe : t' ≠ 0 := fun h => htNonconstant c (sub_eq_zero.1 h)
  have htPrimeNonconstant : ∀ c' : k, t' ≠ algebraMap k E c' := by
    intro c' h
    apply htNonconstant (c' + c)
    rw [map_add, ← h, sub_add_cancel]
  have hNoOtherRoot : ∀ Q : Place5 k E, Q.le_ack_five_factorial_add F = P0 → Q.OrderAtLeast3 0 t' :=
    fun Q hQ => Q.bounded_sub8 hM hA (hreg Q hQ) (Q.ordGe_zero_algebraMap hK0 c)
  have htPrimeVanish : determinantIdx.OrderAtLeast3 1 t' := determinantIdx.sub_val_upperTail hV (hreg determinantIdx hPEq)
  set x := Algebra.norm F t' with hxDef
  have hx0 : x ≠ 0 := Algebra.norm_ne_zero_iff.2 hTPrimeNe
  choose S hS hValEq using fun P : Place5 k F => hC.regularMatrix k F E P t' hTPrimeNe
  have hpos : 1 ≤ P0.order3 x := by
    rw [hValEq P0]
    have hnn : ∀ Q ∈ S P0, 0 ≤ Q.order3 t' :=
      fun Q hQ => (Q.upperTail_iff_of_ne_zero hTPrimeNe).1 (hNoOtherRoot Q ((hS P0 Q).2 hQ))
    have hQMem10 : determinantIdx ∈ S P0 := (hS P0 determinantIdx).1 hPEq
    calc (1 : ℤ) ≤ determinantIdx.order3 t' := (determinantIdx.upperTail_iff_of_ne_zero hTPrimeNe).1 htPrimeVanish
      _ ≤ ∑ Q ∈ S P0, Q.order3 t' := Finset.single_le_sum hnn hQMem10
  have hNotInBaseField : ∀ c' : k, x ≠ algebraMap k F c' := by
    intro c' h
    by_cases hc' : c' = 0
    · exact hx0 (by rw [h, hc', map_zero])
    · have h1 := hK0 k F P0 c' hc'
      rw [← h] at h1
      omega
  obtain ⟨D, hD⟩ := hC.valMul2 k F x hNotInBaseField
  refine ⟨⟨x, D, hD⟩, ?_⟩
  show finrank k⟮x⟯ F ≤ finrank k⟮t⟯ E
  obtain ⟨-, hpx⟩ := hC.poleDegree k F x hNotInBaseField
  obtain ⟨-, hGenSame⟩ := hC.poleDegree k E t' htPrimeNonconstant
  have hadj : (k⟮t'⟯ : IntermediateField k E) = k⟮t⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact sub_mem (mem_adjoin_simple_self k t) (IntermediateField.algebraMap_mem _ c)
    · rw [adjoin_simple_le_iff]
      have h1 := add_mem (mem_adjoin_simple_self k t') (IntermediateField.algebraMap_mem k⟮t'⟯ c)
      rwa [htPrimeDef3, sub_add_cancel] at h1
  have key : (principalDivisor k x).poleDegree ≤ (principalDivisor k t').poleDegree := by
    simp only [Divisor2.poleDegree, Finsupp.sum]
    have hNegPartSumLe : ∑ P ∈ (principalDivisor k x).support, max 0 (-(principalDivisor k x P)) ≤
        ∑ P ∈ (principalDivisor k x).support, ∑ Q ∈ S P, max 0 (-Q.order3 t') := by
      apply Finset.sum_le_sum
      intro P _
      rw [principal_divisor_apply2 hCProp hx0 P, hValEq P]
      apply max_le
      · exact Finset.sum_nonneg (fun Q _ => le_max_left _ _)
      · rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum (fun Q _ => le_max_right _ _)
    have hdisj : ((principalDivisor k x).support : Set (Place5 k F)).PairwiseDisjoint S := by
      intro P _ P' _ hNonzero
      rw [Function.onFun, Finset.disjoint_left]
      intro Q hQ hQ'
      exact hNonzero (((hS P Q).2 hQ).symm.trans ((hS P' Q).2 hQ'))
    rw [← Finset.sum_biUnion hdisj] at hNegPartSumLe
    refine hNegPartSumLe.trans ?_
    have hSumFilterNe := Finset.sum_filter_of_ne (s := (principalDivisor k x).support.biUnion S)
      (f := fun Q => max 0 (-Q.order3 t')) (p := fun Q => Q ∈ (principalDivisor k t').support) (by
        intro Q _ hQ
        rw [Finsupp.mem_support_iff, principal_divisor_apply2 hCProp hTPrimeNe Q]
        intro h0
        rw [h0] at hQ
        simp at hQ)
    rw [← hSumFilterNe]
    calc _ ≤ ∑ Q ∈ (principalDivisor k t').support, max 0 (-Q.order3 t') :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun Q hQ => (Finset.mem_filter.1 hQ).2)
            (fun Q _ _ => le_max_left _ _)
      _ = ∑ Q ∈ (principalDivisor k t').support, max 0 (-(principalDivisor k t' Q)) :=
          Finset.sum_congr rfl (fun Q _ => by rw [principal_divisor_apply2 hCProp hTPrimeNe Q])
  rw [← hadj]
  have h := key
  rw [hpx, hGenSame] at h
  exact_mod_cast h

end ArithmeticCore.ValuedFunctionFields.Slope3
