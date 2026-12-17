/- Reading edition
Proves that reductions land in the expected space, using ground relations, local ring data
and the generator twist step together with the closure toolkit.
-/

import P.Arithmetic.G.GluingAndOrthonormalityStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas
import P.Arithmetic.R.ResidueReductionCalculus

namespace ArithmeticCore.ValuedFunctionFields.Statements3

open Module Conjugation
open scoped Classical NNReal

theorem reduction_lands_step_holds : ReductionLandsStep := by
  intro hGround K hGraph L Ω F _ _ _ _ _ _ t ht X b S M hP n E hE q hq hv
  have cl := hGround.saturated_of_lift_base
  have hM := K.fill L Ω F t ht X b S M hP
  by_cases q0 : q = 0
  · rw [show M.reduceQuotientByDerivPow X n q = 0 from funext fun i => by simp [q0, GaussianRayAgreement.reduceQuotientByDerivPow, hP.toIsReductionModel.reduce_zero5]]
    exact zero_mem _
  choose a1 a2 a3 u u0 u1 hLeMul3 hLeU using fun β => hGraph L Ω F t ht X b S M hP β n q
  have sg := (K.skel L S).2.2.1
  have low : ∀ β x, M.Over x β → 0 ≤ x.order3 (q * M.gen X β ^ n) + E x := fun β x hx => by
    have := (x.upperTail_iff_of_ne_zero q0).1 ((mem_graded_piece_iff_order_bounds cl).1 hq x)
    rw [a3 β q0 x hx]
    omega
  have hEZero : ∀ β ∈ S.nodeSupport2, ∀ x, M.Over x β → E x = 0 := fun β hβ x hx =>
    by_contra fun c => hE x c (hx.elim (· ▸ hβ) (· ▸ S.swap_mem_branches_iff.2 hβ))
  have mem : ∀ β ∈ S.nodeSupport2, q * M.gen X β ^ n ∈ M.CoordPolynomial β := fun β hβ =>
    ⟨fun x hx => Or.inr (by simpa [hEZero β hβ x hx] using low β x hx), a1 β ▸ hv _, a2 β ▸ hv _⟩
  have hRedNe : ∀ β : S.ComponentPlace, M.reduceQuotientByDerivPow X n q β.1 ≠ 0 → M.red β.1 (q * M.gen X β ^ n) ≠ 0 ∧
      β.2.order3 (M.red β.1 (q * M.gen X β ^ n)) =
        β.2.order3 (M.reduceQuotientByDerivPow X n q β.1) + n * ((S.X β.1).K β.2 + S.indicatorDivisor β.1 β.2) := fun β h => by
    have h1 := mul_ne_zero h (zpow_ne_zero n (sg β).1)
    rw [hLeU β (hv _), cl.existence3 _ _ _ _ _ h1 (u0 β), cl.existence3 _ _ _ _ _ h (zpow_ne_zero n (sg β).1),
      β.2.order_zpow2 cl.existence3 (sg β).1, (sg β).2, u1, add_zero]
    exact ⟨mul_ne_zero h1 (u0 β), rfl⟩
  have hValEq : ∀ β ∈ S.nodeSupport2, β.2.val (M.reduceQuotientByDerivPow X n q β.1 * S.gen β ^ n) = β.2.val (M.red β.1 (q * M.gen X β ^ n)) :=
    fun β hβ => by
      rw [← mul_div_cancel_right₀ (_ * _) (u0 β), ← hLeU β (hv _),
        β.2.val_div5 cl (hM.value β _ (mem β hβ)).1 (u0 β) (u1 β), hLeMul3 β hβ, div_one]
  refine Submodule.subset_span ⟨fun i => (mem_graded_piece_iff_order_bounds cl).2 fun P => (eq_or_ne _ 0).imp_right fun h0 => ?_, fun β hβ => ?_⟩
  · obtain ⟨hRed, e⟩ := hRedNe ⟨i, P⟩ h0
    suffices 0 ≤ P.order3 (M.red i (q * M.gen X ⟨i, P⟩ ^ n)) + M.eval2 ⟨i, P⟩ E by
      rw [Finsupp.add_apply, Finsupp.smul_apply, M.push_eq_genericFiber, smul_eq_mul]
      simp only [] at e
      linarith
    by_cases hβ : (⟨i, P⟩ : S.ComponentPlace) ∈ S.nodeSupport2
    · rw [M.fiber_degree_eq_zero fun x hx c => hE x (Finsupp.mem_support_iff.1 hx) (c ▸ hβ), add_zero]
      exact (P.upperTail_iff_of_ne_zero hRed).1 (hM.value _ _ (mem _ hβ)).1
    · have v1 := (hM.toIsReductionModel.val_eq_one_iff_reduce_ne_zero (a1 ⟨i, P⟩ ▸ hv i)).2 hRed
      replace low := low ⟨i, P⟩
      generalize q * M.gen X ⟨i, P⟩ ^ n = a at *
      have a0 : a ≠ 0 := fun h => by simp [h] at v1
      have e1 := hM.slope ⟨i, P⟩ a 1 1 (by rwa [one_smul]) (by rwa [S.not_mem_branches_iff.1 hβ, one_smul])
      have e2 := M.finsum_over_eq_fiber (principalDivisor Ω a) ⟨i, P⟩
      simp only [if_neg hβ, add_zero, principal_divisor_apply2 cl.finiteSupport2 a0, one_smul] at e1 e2
      have hFiberAdd : M.eval2 ⟨i, P⟩ (principalDivisor Ω a + E) = M.eval2 ⟨i, P⟩ (principalDivisor Ω a) + M.eval2 ⟨i, P⟩ E :=
        Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp
      rw [← e1, e2, ← hFiberAdd]
      refine Finset.sum_nonneg fun x _ => ?_
      simp only [Finsupp.add_apply, principal_divisor_apply2 cl.finiteSupport2 a0]
      split_ifs with c
      exacts [low x (Or.inl c), le_rfl]
  · have hβ' := S.swap_mem_branches_iff.2 hβ
    rw [hValEq β hβ, hValEq _ hβ', hM.node_values_agree b.2.1 (mem β hβ), ← Place5.val_smul2 _ cl _ (hM.value _ _ (mem _ hβ')).1,
      ← (valuation_le_one_and_reduction_smul hM (approx_self _) (mem _ hβ').2.1).2, (K.jetData L Ω F t ht X b S M hP β hβ).1, Algebra.smul_def,
      map_zpow₀, map_zpow₀, mul_left_comm, ← mul_zpow]
    simp

end ArithmeticCore.ValuedFunctionFields.Statements3
