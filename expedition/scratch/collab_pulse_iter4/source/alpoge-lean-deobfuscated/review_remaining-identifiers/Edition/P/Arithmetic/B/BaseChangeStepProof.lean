/- Reading edition
Proves the base change step from ground relations and local ring data, using the closure
toolkit and the model fill construction to transport properties across fields.
-/

import P.Arithmetic.G.GluingAndOrthonormalityStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas

namespace ArithmeticCore.ValuedFunctionFields.Statements3

open scoped Classical NNReal

theorem base_change_step_holds2 : LocalDataApproximationReduction := by
  intro hLemma K L Ω F _ _ _ _ _ _ t ht X b S M hP s G E hs hG
  have cl := hLemma.saturated_of_lift_base
  have hM := K.fill L Ω F t ht X b S M hP
  choose pt hPoint4 using hM.exists_gauss_norm_eq_weighted_coeff
  have v1 : ∀ β ∈ S.nodeSupport2, M.v β.1 ((s β.1)⁻¹ • G β) = 1 := fun β hβ => by
    rw [hM.toIsReductionModel.val_smul3, (hG β hβ).2.1, map_inv₀, inv_mul_cancel₀ (by simpa using hs _)]
  have hGNeZero : ∀ β ∈ S.nodeSupport2, G β ≠ 0 := fun β hβ h => by simpa [h] using v1 β hβ
  obtain ⟨D, hD⟩ : ∃ D : Divisor2 Ω F, ∀ x, D x = if M.sp x ∈ S.nodeSupport2 then x.order3 (G (M.sp x)) else
      if x = pt (M.sp x) then E (M.sp x).1 (M.sp x).2 else 0 := by
    refine ⟨_, Divisor2.assemble_apply _ (((S.nodeSupport2.finite_toSet.biUnion fun β hβ => cl.finiteSupport2 Ω F _ (hGNeZero β hβ)).union
      ((Finset.univ.sigma fun i => (E i).support).finite_toSet.image pt)).subset fun x hx => ?_)⟩
    rw [Function.mem_support] at hx
    split_ifs at hx with c1 c2
    exacts [Or.inl (Set.mem_biUnion (Finset.mem_coe.2 c1) hx), Or.inr ⟨M.sp x, by simpa using hx, c2.symm⟩,
      (hx rfl).elim]
  have hDOverEq : ∀ β ∈ S.nodeSupport2, ∀ x, M.Over x β → D x = x.order3 (G β) := fun β hβ x hx => by
    rcases hx with h | h <;> rw [hD, h]
    exacts [if_pos hβ, by rw [if_pos (S.swap_mem_branches_iff.2 hβ), (hG β hβ).1]]
  have hGenericFiberEq : ∀ β ∉ S.nodeSupport2, M.eval2 β D = E β.1 β.2 := fun β hβ => by
    have hSpEq : ∀ x, M.Over x β → M.sp x = β := fun x h => h.elim id fun h => h.trans (S.not_mem_branches_iff.1 hβ)
    have := M.finsum_over_eq_fiber D β
    rw [if_neg hβ, add_zero, finsum_eq_single (fun x => ∑ᶠ _ : M.Over x β, D x) (pt β) fun x hx =>
      finsum_eq_if.trans (ite_eq_right_iff.2 fun h => by rw [hD, hSpEq x h, if_neg hβ, if_neg hx]),
      finsum_eq_if, if_pos (hPoint4 β), hD, hSpEq _ (hPoint4 β), if_neg hβ,
      if_pos rfl] at this
    exact this.symm
  refine ⟨D, ?_, hDOverEq, fun x h h' => by rw [hD, if_neg h, h', ite_self], fun a ha haProp => ?_⟩
  · have sub : S.nodeSupport2 ⊆ S.nodeSupport2 ∪ (D.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support) :=
      Finset.subset_union_left
    rw [M.degree_eq_sum_fiber D _ fun x hx => Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hx)), S.sum_degree_eq_sum_support E
      (S.nodeSupport2 ∪ (D.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support)) fun i P h => by simp [h],
      ← Finset.sum_sdiff sub, ← Finset.sum_sdiff sub,
      Finset.sum_congr rfl fun β h => hGenericFiberEq β (Finset.mem_sdiff.1 h).2, add_right_inj]
    have : ∑ β ∈ S.nodeSupport2, (M.eval2 β D + M.eval2 (S.other4 β) D) = ∑ β ∈ S.nodeSupport2, (E β.1 β.2 + E (S.other4 β).1 (S.other4 β).2) :=
      Finset.sum_congr rfl fun β hβ => by
        have hβ' := S.swap_mem_branches_iff.2 hβ
        have e1 := M.finsum_over_eq_fiber D β
        have e2 := hM.slope β (G β) _ _ (v1 β hβ) ((hG β hβ).1 ▸ v1 _ hβ')
        rw [if_pos hβ] at e1 e2
        rw [← e1, finsum_congr fun x => finsum_congr (hDOverEq β hβ x), e2, ← (hG β hβ).2.2, ← (hG _ hβ').2.2, GaussianRayAgreement.reduceScaledValue,
          GaussianRayAgreement.reduceScaledValue, (hG β hβ).1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, S.sum_partner_eq_sum fun β => M.eval2 β D,
      S.sum_partner_eq_sum fun β => E β.1 β.2] at this
    omega
  · rw [cl.spaceMono] at ha
    have red : ∀ β ∈ S.nodeSupport2, M.v β.1 (a * G β) ≤ 1 ∧
        M.red β.1 (a * G β) = M.red β.1 (s β.1 • a) * M.reduceScaledValue s G β := fun β hβ => by
      rw [show a * G β = (s β.1 • a) * ((s β.1)⁻¹ • G β) by rw [smul_mul_smul_comm, mul_inv_cancel₀ (hs _), one_smul]]
      exact ⟨hM.toIsReductionModel.val_mul_le_one2 (haProp _) (v1 β hβ).le, hM.addLe _ _ _ (haProp _) (v1 β hβ).le⟩
    have mem : ∀ β ∈ S.nodeSupport2, a * G β ∈ M.CoordPolynomial β := fun β hβ =>
      ⟨fun x hx => by simpa using x.bounded_mul67 cl.existence3 (ha x) (Or.inr (hDOverEq β hβ x hx).le), (red β hβ).1,
        (hG β hβ).1 ▸ (red _ (S.swap_mem_branches_iff.2 hβ)).1⟩
    refine ⟨fun i => (cl.spaceMono _ _ _ _).2 fun P => (eq_or_ne _ 0).imp_right fun h0 => ?_, fun β hβ => ?_⟩
    · by_cases hβ : (⟨i, P⟩ : S.ComponentPlace) ∈ S.nodeSupport2
      · have hElemNeZero : M.reduceScaledValue s G ⟨i, P⟩ ≠ 0 := (hM.toIsReductionModel.val_eq_one_iff_reduce_ne_zero (v1 _ hβ).le).1 (v1 _ hβ)
        have := (hM.value _ _ (mem _ hβ)).1
        rw [(red _ hβ).2, Place5.upperTail_iff_of_ne_zero _ (mul_ne_zero h0 hElemNeZero), cl.existence3 _ _ _ _ _ h0 hElemNeZero, (hG _ hβ).2.2] at this
        exact neg_le_iff_add_nonneg.2 this
      · have u1 := (hM.toIsReductionModel.val_eq_one_iff_reduce_ne_zero (haProp i)).2 h0
        have a0 : a ≠ 0 := fun h => by simp [h] at u1
        have e1 := hM.slope ⟨i, P⟩ a _ (s i) u1 (by rwa [S.not_mem_branches_iff.1 hβ])
        have e2 := M.finsum_over_eq_fiber (principalDivisor Ω a) ⟨i, P⟩
        simp only [if_neg hβ, add_zero, principal_divisor_apply2 cl.finiteSupport2 a0] at e1 e2
        have hFiberAdd : M.eval2 ⟨i, P⟩ (principalDivisor Ω a + D) = M.eval2 ⟨i, P⟩ (principalDivisor Ω a) + M.eval2 ⟨i, P⟩ D :=
          Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp
        rw [neg_le_iff_add_nonneg, ← e1, e2, ← hGenericFiberEq _ hβ, ← hFiberAdd]
        refine Finset.sum_nonneg fun x _ => ?_
        have := (x.upperTail_iff_of_ne_zero a0).1 (ha x)
        simp only [Finsupp.add_apply, principal_divisor_apply2 cl.finiteSupport2 a0]
        split_ifs <;> omega
    · rw [one_mul, ← (red β hβ).2, ← (red _ (S.swap_mem_branches_iff.2 hβ)).2, (hG β hβ).1]
      exact hM.node_values_agree b.2.1 (mem β hβ)

end ArithmeticCore.ValuedFunctionFields.Statements3
