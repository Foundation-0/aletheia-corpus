/- Reading edition
Derives a conditional structural property from the bounded-slope input by extracting
generation, identity, structure and section facts and combining them under a bound
hypothesis.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem structure_from_generators : NonvanishingVertexStep := by
  intro T hV hTInput L _ S γ n hB hn
  have hC := T.point_bound_inputs.saturated_of_lift_base
  obtain ⟨hd, -, hgen, hIdentity, hSkelAux, hSkelSixth, -⟩ := T.point_bound_inputs.model.skel L S
  have sec := fun (y : ∀ i, S.K i) => hSkelSixth n 0 y (fun _ _ => rfl)
  have hBooleanNonzero : ∀ β ∈ S.positiveDegreeBranches, ∃ y ∈ S.gluedDifferentials n 0, β.2.val (y β.1 * S.gen β ^ n) ≠ 0 := by
    intro β hβ
    have hBetaMem : β ∈ S.nodeSupport2 := (Finset.mem_filter.mp hβ).1
    obtain ⟨h2, -⟩ := (hSkelAux hB β hBetaMem).2 hβ
    obtain ⟨-, hIdSecond, -⟩ := hIdentity β hBetaMem h2
    obtain ⟨y, hy, hWitness⟩ := hV L S {β} n (fun _ => 1) hB (by simpa using hβ)
      (by simpa using hIdSecond) (by omega)
    exact ⟨y, hy, by rw [hWitness β (Finset.mem_singleton_self β)]; exact one_ne_zero⟩
  have hBranchNonzero : ∀ β ∈ S.nodeSupport2, ∃ y ∈ S.gluedDifferentials n 0, β.2.val (y β.1 * S.gen β ^ n) ≠ 0 := by
    intro β hβ
    by_cases hpos : 0 < S.d β.1
    · exact hBooleanNonzero β (Finset.mem_filter.mpr ⟨hβ, hpos⟩)
    · have h0 : S.d β.1 = 0 := le_antisymm (not_lt.mp hpos) (hB.1 β.1).1
      have hEquivMem : S.other4 β ∈ S.positiveDegreeBranches :=
        Finset.mem_filter.mpr ⟨S.swap_mem_branches_iff.mpr hβ, (hB.2 β hβ).mp h0⟩
      obtain ⟨y, hy, hWitness⟩ := hBooleanNonzero _ hEquivMem
      refine ⟨y, hy, ?_⟩
      rw [((sec y).mp hy).2 β hβ]
      exact mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hWitness
  obtain ⟨j, Q⟩ := γ
  by_cases hγ : (⟨j, Q⟩ : S.ComponentPlace) ∈ S.nodeSupport2
  · exact hBranchNonzero _ hγ
  by_cases hpos : 0 < S.d j
  · exact (hTInput L S ⟨j, Q⟩ n hpos).1 hn hγ
  have h0 : S.d j = 0 := le_antisymm (not_lt.mp hpos) (hB.1 j).1
  have hg : genus2 L (S.K j) = 0 := (hB.1 j).2 h0
  have hValPos : 0 < S.val j := by
    have := hd j
    rw [h0, hg] at this
    omega
  obtain ⟨⟨i, P⟩, hP⟩ := Finset.card_pos.mp hValPos
  obtain ⟨hPMem, rfl⟩ := Finset.mem_filter.mp hP
  obtain ⟨y, hy, hWitness⟩ := hBranchNonzero _ hPMem
  refine ⟨y, hy, ?_⟩
  have hy0 : y i ≠ 0 := by
    intro h
    apply hWitness
    change P.val (y i * S.gen ⟨i, P⟩ ^ n) = 0
    rw [h, zero_mul]
    exact (P.val_eq_zero_iff hC (P.upperTail_zero2 0)).mpr (P.upperTail_zero2 1)
  have hR := (hC.spaceMono L (S.K i) _ (y i)).mp (((sec y).mp hy).1 i)
  set D : Divisor2 L (S.K i) := principalDivisor L (y i) + (n • (S.X i).K + n • S.indicatorDivisor i) with hD
  have hDEval : ∀ R : Place5 L (S.K i), D R = R.order3 (y i) + (n * (S.X i).K R + n * S.indicatorDivisor i R) := by
    intro R
    simp [hD, principal_divisor_apply2 hC.finiteSupport2 hy0]
  have hDNonneg : ∀ R : Place5 L (S.K i), 0 ≤ D R := by
    intro R
    have := (R.upperTail_iff_of_ne_zero hy0).mp (hR R)
    simp at this
    rw [hDEval]
    linarith
  have hDegZero : D.indexWeight = 0 := by
    rw [hD, Divisor2.degree_add3, Divisor2.degree_add3, Divisor2.degree_zsmul, Divisor2.degree_zsmul,
      hC.gluingBound L (S.K i) (y i) hy0]
    have : S.d i = ((S.X i).K + S.indicatorDivisor i).indexWeight := rfl
    rw [Divisor2.degree_add3] at this
    rw [← mul_add, ← this, h0]
    ring
  have hDQZero : D Q = 0 := by
    by_cases hQ : Q ∈ D.support
    · unfold Divisor2.indexWeight Finsupp.sum at hDegZero
      exact (Finset.sum_eq_zero_iff_of_nonneg fun R _ => hDNonneg R).mp hDegZero Q hQ
    · exact Finsupp.notMem_support_iff.mp hQ
  obtain ⟨hg0, hGenSpec⟩ := hgen ⟨i, Q⟩
  have hProdNe : y i * S.gen ⟨i, Q⟩ ^ n ≠ 0 := mul_ne_zero hy0 (zpow_ne_zero _ hg0)
  have hValZero : Q.order3 (y i * S.gen ⟨i, Q⟩ ^ n) = 0 := by
    rw [hC.existence3 L (S.K i) Q _ _ hy0 (zpow_ne_zero _ hg0), Q.order_zpow2 hC.existence3 hg0]
    change Q.order3 (y i) + n * Q.order3 (S.gen ⟨i, Q⟩) = 0
    rw [hGenSpec]
    rw [hDEval] at hDQZero
    change Q.order3 (y i) + n * ((S.X i).K Q + S.indicatorDivisor i Q) = 0
    linarith
  exact (Q.val_ne_zero_iff2 hC hProdNe ((Q.upperTail_iff_of_ne_zero hProdNe).mpr hValZero.ge)).mpr hValZero

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
