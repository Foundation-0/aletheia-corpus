/- Reading edition
Proves the degree theory step for simultaneous poles across all components. It uses the
skeleton axioms, the ground structure and controlled generators, with a divisibility
hypothesis.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.LocalData

open Module
open scoped NNReal Classical

theorem degree_theory_of_local_data : DegreeTheoryOfInputs := by
  intro G hS hG hHyp hO L Ω F _ _ _ _ _ _ t hB X b S M hM
  have cl := G.saturated_of_lift_base
  have hV := hM.toIsReductionModel
  obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
  have hz : ∀ i, X.D (M.z i) ^ (-1 : ℤ) ≠ 0 := fun i => zpow_ne_zero _ (h1 _ _ (h2 S _ hV i).1).1
  choose c _ hc using fun i => hV.exists_smul_valuation_eq_one (h2 S _ hV i).2.1 (hz i)
  have h0 : ∀ i, M.red i (c i • X.D (M.z i) ^ (-1 : ℤ)) ≠ 0 := fun i => (hV.val_eq_one_iff_reduce_ne_zero (hc i).le).1 (hc i)
  let E : ∀ i, Divisor2 L (S.K i) := fun i => principalDivisor L (M.red i (c i • X.D (M.z i) ^ (-1 : ℤ))) + ((S.X i).K + S.indicatorDivisor i)
  have key : ∀ β : S.ComponentPlace, M.v β.1 (c β.1 • M.gen X β) = 1 ∧ β.2.order3 (M.red β.1 (c β.1 • M.gen X β)) = E β.1 β.2 := by
    intro β
    obtain ⟨-, g1, -, g2⟩ := hHyp L Ω F t hB X b S M hM β
    obtain ⟨hPosLevel, hInvariance⟩ := (hS L S).2.2.1 β
    have e : c β.1 • M.gen X β = c β.1 • X.D (M.z β.1) ^ (-1 : ℤ) * (M.gen X β / X.D (M.z β.1) ^ (-1 : ℤ)) := by
      rw [smul_mul_assoc, mul_div_cancel₀ _ (hz _)]
    have hCoeffNeZero : M.reduceQuotientByDerivPow X (-1) (M.gen X β) β.1 ≠ 0 := (hV.val_eq_one_iff_reduce_ne_zero g1.le).1 g1
    rw [β.2.order_div9 cl.existence3 hCoeffNeZero hPosLevel, sub_eq_zero] at g2
    refine ⟨by rw [e, map_mul, hc, one_mul]; exact g1, ?_⟩
    rw [e, hV.addLe _ _ _ (hc _).le g1.le, Finsupp.add_apply, Finsupp.add_apply, principal_divisor_apply2 cl.finiteSupport2 (h0 _),
      ← hInvariance, ← g2]
    exact cl.existence3 _ _ _ _ _ (h0 _) hCoeffNeZero
  let φ : S.ComponentPlace → ℤ := fun β => M.eval2 β X.K - E β.1 β.2
  have up : ∀ β, ∑ᶠ (x) (_ : M.Over x β), x.order3 (M.gen X β) =
      M.eval2 β X.K + if β ∈ S.nodeSupport2 then M.eval2 (S.other4 β) X.K else 0 := fun β => by
    rw [← M.finsum_over_eq_fiber]
    exact finsum_congr fun x => finsum_congr fun hx => (hHyp L Ω F t hB X b S M hM β).1 x hx
  have smooth : ∀ β ∉ S.nodeSupport2, φ β = 0 := fun β hβ => by
    have := hM.slope β _ _ (c β.1) (key β).1 (by rw [S.not_mem_branches_iff.1 hβ]; exact (key β).1)
    rw [up, if_neg hβ, if_neg hβ, (key β).2] at this
    simp only [φ]
    omega
  have node : ∀ β ∈ S.nodeSupport2, φ β + φ (S.other4 β) = 0 := fun β hβ => by
    have e : -c (S.other4 β).1 • M.gen X β = c (S.other4 β).1 • M.gen X (S.other4 β) := by
      rw [(hO L Ω F t hB X b S M hM β hβ).1, neg_smul, smul_neg]
    have := hM.slope β _ _ (-c (S.other4 β).1) (key β).1 (e ▸ (key _).1)
    rw [up, if_pos hβ, if_pos hβ, (key β).2, e, (key _).2] at this
    simp only [φ]
    omega
  let T : Finset S.ComponentPlace := S.nodeSupport2 ∪ (X.K.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support)
  have s1 := M.degree_eq_sum_fiber X.K T fun x hx =>
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  have s2 := S.sum_degree_eq_sum_support E T fun i P h => Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩))
  have hSumSubset : ∑ β ∈ S.nodeSupport2, φ β = ∑ β ∈ T, φ β := Finset.sum_subset Finset.subset_union_left fun β _ h => smooth β h
  have hSumZero := Finset.sum_eq_zero node
  rw [Finset.sum_add_distrib, S.sum_partner_eq_sum, hSumSubset, Finset.sum_sub_distrib, ← s1, ← s2, cl.degreeAdd] at hSumZero
  have hSumD : ∑ i, (E i).indexWeight = ∑ i, S.d i := Finset.sum_congr rfl fun i _ => by
    rw [Divisor2.degree_add3, cl.gluingBound _ _ _ (h0 i), zero_add]
    rfl
  change ∑ i, S.d i = 2 * genus2 Ω F - 2
  omega

end ArithmeticCore.ValuedFunctionFields.LocalData
