/- Reading edition
Proves the interpolation data step from the ground relation and related hypotheses. A
helper shows that two distinct points over one node with nonnegative remaining weights and
zero total weight have nonpositive combined weight.
-/

import P.Arithmetic.G.GluingAndOrthonormalityStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas
import P.Arithmetic.R.ResidueReductionCalculus

namespace ArithmeticCore.ValuedFunctionFields.Statements3

open Module Conjugation
open scoped Classical NNReal

theorem FieldSystem.add_coeff_le_zero_of_degree_zero {L : Type} [Field L] {S : NodalConfiguration L} (E : ∀ i, Divisor2 L (S.K i)) (δ γ : S.ComponentPlace) (h : γ.1 = δ.1)
    (hNonzero : γ ≠ δ) (h0 : (E δ.1).indexWeight = 0) (hp : ∀ ε : S.ComponentPlace, ε.1 = δ.1 → ε ≠ δ → ε ≠ γ → 0 ≤ E ε.1 ε.2) :
    E δ.1 δ.2 + E γ.1 γ.2 ≤ 0 := by
  obtain ⟨i, P⟩ := δ
  obtain ⟨j, Q⟩ := γ
  obtain rfl : j = i := h
  rw [← h0, Divisor2.indexWeight, Finsupp.sum_of_support_subset _ (Finset.subset_union_left (s₂ := {P, Q})) _ (by simp),
    ← Finset.sum_pair (f := E j) fun e : P = Q => hNonzero (by rw [e])]
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun R _ c => hp ⟨j, R⟩ rfl ?_ ?_ <;>
    exact fun e => c (by cases e; simp)

theorem interpolation_data : InterpolationDataStep := by
  intro hHyp K hKey cn L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β he
  have cl := hHyp.saturated_of_lift_base
  have hβ : β ∈ S.nodeSupport2 := (Finset.mem_filter.1 he).1
  obtain ⟨-, hSkel, sg, fr, bp, -⟩ := K.skel L S
  obtain ⟨f1, f2, -, hFrAux⟩ := fr β hβ ((bp hB β hβ).2 he).1
  have ln := fun γ => (K.coord L Ω F t ht X b S M hM.pre γ).2.2.2
  refine ⟨add_pos (ln β hβ).1 (ln _ f1).1, fun n hn => ?_⟩
  have key : ∀ q ∈ X.R n 0, ∀ γ : S.ComponentPlace, M.differentialNorm X n γ.1 q = 1 → (∀ x, M.Over x γ → x.OrderAtLeast3 0 (q * M.gen X γ ^ n)) ∧
      M.v γ.1 (q * M.gen X γ ^ n) = 1 ∧ M.v (S.other4 γ).1 (q * M.gen X γ ^ n) = M.differentialNorm X n (S.other4 γ).1 q ∧
      γ.2.order3 (M.red γ.1 (q * M.gen X γ ^ n)) = γ.2.order3 (M.reduceQuotientByDerivPow X n q γ.1 * S.gen γ ^ n) ∧
      γ.2.order3 (M.reduceQuotientByDerivPow X n q γ.1 * S.gen γ ^ n) = (principalDivisor L (M.reduceQuotientByDerivPow X n q γ.1) + n • ((S.X γ.1).K + S.indicatorDivisor γ.1)) γ.2 := by
    intro q hq γ h
    obtain ⟨a1, a2, a3, u, u0, u1, -, hKeyAux⟩ := hKey L Ω F t ht X b S M hM.pre γ n q
    have q0 : q ≠ 0 := fun e => by simp [e, GaussianRayAgreement.differentialNorm] at h
    have hNeZero : M.reduceQuotientByDerivPow X n q γ.1 ≠ 0 := (hM.toIsReductionModel.val_eq_one_iff_reduce_ne_zero h.le).1 h
    refine ⟨fun x hx => Or.inr ?_, a1.trans h, a2, ?_, ?_⟩
    · rw [a3 q0 x hx]
      simpa [neg_le_iff_add_nonneg] using (x.upperTail_iff_of_ne_zero q0).1 ((mem_graded_piece_iff_order_bounds cl).1 hq x)
    · rw [hKeyAux h.le, cl.existence3 _ _ _ _ _ (mul_ne_zero hNeZero (zpow_ne_zero n (sg γ).1)) u0, u1, add_zero]
    · rw [cl.existence3 _ _ _ _ _ hNeZero (zpow_ne_zero n (sg γ).1), γ.2.order_zpow2 cl.existence3 (sg γ).1, (sg γ).2,
        Finsupp.add_apply, principal_divisor_apply2 cl.finiteSupport2 hNeZero]
      rfl
  have hRCases : ∀ q ∈ X.R n 0, ∀ γ ∉ S.nodeSupport2, M.differentialNorm X n γ.1 q = 1 →
      0 ≤ (principalDivisor L (M.reduceQuotientByDerivPow X n q γ.1) + n • ((S.X γ.1).K + S.indicatorDivisor γ.1)) γ.2 := fun q hq γ hγ h => by
    obtain ⟨hDegree35, hValLt19, -, hValEq49, hKeyFifth⟩ := key q hq γ h
    rw [← hKeyFifth, ← hValEq49, ← γ.2.upperTail_iff_of_ne_zero ((hM.toIsReductionModel.val_eq_one_iff_reduce_ne_zero hValLt19.le).1 hValLt19)]
    exact (hM.value γ _ ⟨hDegree35, hValLt19.le, by rw [S.not_mem_branches_iff.1 hγ]; exact hValLt19.le⟩).1
  have cc : ∀ q ∈ X.R n 0, ∀ γ ∈ S.nodeSupport2, M.differentialNorm X n γ.1 q = 1 →
      size2 (M.differentialNorm X n (S.other4 γ).1 q) ≤ γ.2.order3 (M.reduceQuotientByDerivPow X n q γ.1 * S.gen γ ^ n) * M.branchLength γ := fun q hq γ hγ h => by
    obtain ⟨hDegree35, hValLt19, hKeyThird, hValEq49, -⟩ := key q hq γ h
    rw [← hKeyThird, ← hValEq49]
    exact (K.stepBound8 L Ω F t ht X b S M hM.pre γ hγ _ hDegree35 hValLt19).1
  intro q hq h
  have q0 : q ≠ 0 := fun e => by simp [e, GaussianRayAgreement.differentialNorm] at h
  have hDivNe := fun i => div_ne_zero q0 (zpow_ne_zero n (K.vertex L Ω F t ht X b S M hM.pre i).2.2)
  have v0 : ∀ i, M.differentialNorm X n i q ≠ 0 := fun i => (map_ne_zero _).2 (hDivNe i)
  have main : size2 (M.differentialNorm X n (S.proximity2 β).1 q) ≤ β.2.order3 (M.reduceQuotientByDerivPow X n q β.1 * S.gen β ^ n) * M.branchLengthPairSum β := by
    obtain ⟨c, c0, hc⟩ := hM.exists_scale_valuation_one (S.other4 β).1 (hDivNe _)
    replace hc : M.differentialNorm X n (S.other4 β).1 (c • q) = 1 := by rwa [GaussianRayAgreement.differentialNorm, smul_div_assoc]
    have hq' := Submodule.smul_mem _ c hq
    have g1 := S.swap_mem_branches_iff.2 f1
    have g2 := (hFrAux _ g1).2 (Or.inr rfl)
    have hc' : M.differentialNorm X n (S.other4 (S.proximity2 β)).1 (c • q) = 1 := by rwa [g2]
    obtain ⟨hDegree35, hValLt19, -, hValEq49, -⟩ := key q hq β h
    obtain ⟨-, hKeyTwo, -, hKeyFour, hKeyFive⟩ := key _ hq' _ hc
    have e : c • q * M.gen X (S.other4 β) ^ n = (c * (-1) ^ n) • (q * M.gen X β ^ n) := by
      rw [(K.jetData L Ω F t ht X b S M hM.pre β hβ).1, neg_eq_neg_one_mul, mul_zpow]
      simp only [Algebra.smul_def, map_mul, map_zpow₀, map_neg, map_one]
      ring
    have s1 := hM.slope β _ 1 _ (by rwa [one_smul]) (e ▸ hKeyTwo)
    have s2 := M.localOrder_nonneg cl (fun z => by simp [z] at hValLt19) hDegree35
    rw [GaussianRayAgreement.branchOrder, s1, if_pos hβ, one_smul, ← e, hValEq49, hKeyFour, hKeyFive] at s2
    have hSumAux := FieldSystem.add_coeff_le_zero_of_degree_zero (fun i => principalDivisor L (M.reduceQuotientByDerivPow X n (c • q) i) + n • ((S.X i).K + S.indicatorDivisor i)) _ _ g2
      (fun z => f2 (S.swap_injective2 z)) (by
        rw [Divisor2.degree_add3, cl.gluingBound _ _ (M.reduceQuotientByDerivPow X n _ _) ((hM.toIsReductionModel.val_eq_one_iff_reduce_ne_zero hc.le).1 hc),
          Divisor2.degree_zsmul, ← NodalConfiguration.d,
          (hB.2 _ (S.swap_mem_branches_iff.2 hβ)).2 (by rw [S.mapEq]; exact (Finset.mem_filter.1 he).2)]
        simp) fun ε e1 e2 hEThree => by
        simpa only [] using hRCases _ hq' ε (fun z => ((hFrAux ε z).1 e1).elim e2 hEThree) (by rwa [e1])
    have c1 := cc q hq β hβ h
    have c2 := (cc _ hq' _ g1 hc').trans (mul_le_mul_of_nonneg_right (Int.cast_le.2
      (show _ ≤ β.2.order3 (M.reduceQuotientByDerivPow X n q β.1 * S.gen β ^ n) by rw [(key _ hq' _ hc').2.2.2.2]; linarith)) (ln _ g1).1.le)
    have hCongr := congrArg size2 hc
    rw [S.mapEq, (ln _ f1).2] at c2
    rw [normalizedVal_smul hM, neg_log_mul (by simpa using c0) (v0 _)] at c2 hCongr
    rw [GaussianRayAgreement.branchLengthPairSum]
    linarith [neg_log_one]
  refine ⟨fun P hP => Or.inr ?_, main, le_trans ?_ main⟩
  · have := hRCases q hq _ hP h
    rw [Finsupp.add_apply, principal_divisor_apply2 (f := M.reduceQuotientByDerivPow X n q _) cl.finiteSupport2 ((hM.toIsReductionModel.val_eq_one_iff_reduce_ne_zero h.le).1 h)] at this
    simpa [hSkel, hP, neg_le_iff_add_nonneg] using this
  · have := (Finset.le_sup (f := fun i => M.differentialNorm X n i q) (Finset.mem_univ (S.proximity2 β).1)).trans
      (cn L Ω F t ht X b S M hM.pre n (by omega) q hq).2.ge
    exact (negLog_le_iff ((pos_iff_ne_zero.2 (v0 _)).trans_le this).ne' (v0 _)).2 this

end ArithmeticCore.ValuedFunctionFields.Statements3
