/- Reading edition
Combines covering, Bezout-type and summation hypotheses with parameter-count invariance to
prove a pairwise bound for each branch pair in the filtered branch set of a reduction
model.
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem pairwise_bound_of_filtration : StableApproximationStep := by
  intro G K hI hCover hCoverAux hD L Ω F _ _ _ _ _ _ t hB X b S M hM hS β hβ η hη
  have n1 := (Finset.mem_filter.mp hβ).1
  have d1 := (Finset.mem_filter.mp hβ).2
  have sk := K.skel L S
  obtain ⟨v2, e2⟩ := (sk.2.2.2.2.1 hS β n1).2 hβ
  obtain ⟨f1, f2, -, hSkel⟩ := sk.2.2.2.1 β n1 v2
  have hBetaMem := (sk.2.2.2.2.1 hS β n1).1.mp hβ
  have d0 : S.d (S.other4 β).1 = 0 := (hS.2 _ (S.swap_mem_branches_iff.mpr n1)).mpr (by rwa [S.mapEq])
  have tt := (hSkel _ (S.swap_mem_branches_iff.mpr f1)).mpr (.inr rfl)
  obtain ⟨-, -, x1, hCoordLast⟩ := K.coord L Ω F t hB X b S M hM (S.proximity2 β)
  have x0 : M.v (S.other4 (S.proximity2 β)).1 (M.par (S.proximity2 β)) ≠ 0 := (map_ne_zero _).mpr fun h => by simp [h] at x1
  let r : ℝ≥0 := ⟨Real.exp (-η), (Real.exp_pos _).le⟩
  have hrNeZero : r ≠ 0 := fun h => (Real.exp_pos (-η)).ne' (congrArg NNReal.toReal h)
  have r1 : size2 r = η := (congrArg Neg.neg (Real.log_exp _)).trans (neg_neg η)
  obtain ⟨c, c0, c1, c2⟩ := NormalizedPlace.exists_ne_zero_valuation_between hB b
    (max_lt ((negLog_pos_iff x0).mp (hCoordLast f1).1) ((negLog_pos_iff hrNeZero).mp (r1 ▸ hη)))
  have hbcNe : b.1 c ≠ 0 := (map_ne_zero _).mpr c0
  have mid : M.IsAdmissibleScale b.1 (S.proximity2 β) c := ⟨c2, fun _ => (le_max_left _ _).trans_lt c1⟩
  have hE : S.IsOneSidedNodeSet {S.proximity2 β} := fun γ hγ => by
    rw [Finset.mem_singleton.mp hγ]
    exact ⟨f1, fun h => S.mem_int_image_iff.mp f1 (Finset.mem_singleton.mp h)⟩
  have hTopMem := Finset.mem_singleton_self (S.proximity2 β)
  obtain ⟨S₁, M₁, e, new, h₁, R, hm⟩ := hCover L Ω F t hB X b S M hM {S.proximity2 β} (fun _ => c) hE fun γ hγ =>
    Finset.mem_singleton.mp hγ ▸ mid
  have hProjUp : S₁.other4 (e.up β) = e.up (S.other4 β) := R.keep β (fun h => f2 (Finset.mem_singleton.mp h).symm)
    fun h => hBetaMem (Finset.mem_singleton.mp h ▸ e2)
  have hCut := (R.cut _ hTopMem).2
  have m1 := (R.nodes β).mpr n1
  have hNodeMem := (R.nodes _).mpr (S.swap_mem_branches_iff.mpr f1)
  have hValTwo : S₁.val (S₁.other4 (e.up β)).1 = 2 := by rw [hProjUp, e.fst, R.val, v2]
  obtain ⟨g1, g2, hSkelThird, hSkelFourth⟩ := (K.skel L S₁).2.2.2.1 _ m1 hValTwo
  have hTopEq : S₁.proximity2 (e.up β) = S₁.other4 (e.up (S.other4 (S.proximity2 β))) := by
    rcases (hSkelFourth _ hNodeMem).mp (by rw [hProjUp, e.fst, e.fst, tt]) with h | h
    · exact (f2 (S.swap_injective2 (e.up.injective (h.trans hProjUp)))).elim
    · rw [h, S₁.mapEq]
  have hTopNe : (S₁.proximity2 (e.up β)).1 ≠ (e.up β).1 := by
    rw [hTopEq, hCut, e.fst]
    exact ((R.newBranchProps _ hTopMem).1 _).symm
  have hL : S₁.ContractibleComponents {(S₁.other4 (e.up β)).1} := by
    refine ⟨?_, fun γ hγ h1 h2 => S₁.other γ (S₁.mem_int_image_iff.mp hγ) (h2.trans h1.symm), fun γ hγ h _ => ?_⟩
    · rintro _ rfl
      refine ⟨?_, .inr hValTwo⟩
      rw [hProjUp, e.fst, e.genus2]
      exact (hS.1 _).2 d0
    · rcases (hSkelFourth _ (S₁.swap_mem_branches_iff.mpr hγ)).mp h with h | h <;> rw [S₁.swap_injective2 h]
      · exact hTopNe
      · rw [hSkelThird]
        exact hTopNe.symm
  obtain ⟨S₂, M₂, e', h₂, p1, -, p2, hLast⟩ := hD L Ω F t hB X b S₁ M₁ h₁ _ hL
  obtain ⟨i', hi'⟩ := (p1 (e.up β).1).mp (S₁.other _ (S₁.mem_int_image_iff.mp m1)).symm
  obtain ⟨β', hβ'⟩ := e'.map_inl3 _ _ hi'.symm
  have hBetaMemV : β' ∈ S₂.nodeSupport2 := S₂.mem_int_image_iff.mpr fun h => by
    have := p2 β'
    rw [h, hβ', NodalConfiguration.next, if_pos (Set.mem_singleton _)] at this
    exact g2 this.symm
  have len : M₂.branchLength β' = M.branchLengthPairSum β - size2 (b.1 c) := by
    rw [hLast β' hBetaMemV, hβ', if_pos (Set.mem_singleton _), GaussianRayAgreement.branchLengthPairSum, hTopEq,
      ((K.coord L Ω F t hB X b S₁ M₁ h₁ _).2.2.2 hNodeMem).2, GaussianRayAgreement.branchLength, GaussianRayAgreement.branchLength, hProjUp, hCut, e.fst, e.v, R.par, R.par,
      (hI L Ω F t hB X b S M hM _ c _ c0 mid (hm _ hTopMem)).2.2.2 f1, GaussianRayAgreement.branchLengthPairSum, add_sub_assoc]
    rfl
  refine ⟨S₂, M₂, h₂, β', hBetaMemV, ?_, fun a => ?_, ?_, ?_⟩
  · rw [← e'.v, ← e'.fst, hβ', e.fst, e.v]
  · rw [← e'.ord, hβ', e.ord]
  · have := (negLog_le_iff hbcNe hrNeZero).mpr ((le_max_right _ _).trans c1.le)
    linarith
  · have := (negLog_pos_iff hbcNe).mpr c2
    linarith

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
