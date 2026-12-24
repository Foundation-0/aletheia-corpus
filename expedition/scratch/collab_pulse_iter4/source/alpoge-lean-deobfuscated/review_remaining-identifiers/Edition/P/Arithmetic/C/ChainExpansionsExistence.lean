/- Reading edition
Constructs point expansions at nodes adjacent to contractible components, pairing sibling
expansions so their product is a small nonzero constant of the prescribed log size
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem chain_expansions_exist : ChainExpansionStep := by
  intro G K hT hP L Ω F _ _ _ _ _ _ t hB X b S M hM T hL
  let s := S.nodeSupport2.filter fun β => (S.other4 β).1 ∈ T ∧ S.val (S.other4 β).1 = 2
  have proximity2 : ∀ β ∈ s, S.proximity2 β ∈ s ∧ S.proximity2 β ≠ β ∧ S.proximity2 (S.proximity2 β) = β := by
    intro β hβ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hβ
    obtain ⟨f1, f2, hMem154, hSkel⟩ := (K.skel L S).2.2.2.1 β h1 h2.2
    exact ⟨Finset.mem_filter.mpr ⟨f1, by rwa [(hSkel _ (S.swap_mem_branches_iff.mpr f1)).mpr (.inr rfl)]⟩, f2, hMem154⟩
  obtain ⟨r, hr, r1, -⟩ := exists_involution_transversal S.proximity2 s (fun β h => (proximity2 β h).1) (fun β h => (proximity2 β h).2.2)
    (fun β h => (proximity2 β h).2.1) (fun _ => True) fun _ _ => .inl trivial
  have A : ∀ β ∈ s, ∃ (p p' : F) (c : Ω), M.IsRegularLocalData β p ∧ M.IsRegularLocalData (S.proximity2 β) p' ∧ c ≠ 0 ∧ size2 (b.1 c) = M.branchLengthPairSum β ∧
      p * p' = algebraMap Ω F c := fun β hβ =>
    have h := Finset.mem_filter.mp hβ
    hP L Ω F t hB X b S M hM β h.1 h.2.2 (hL.small _ h.2.1).1 (hL.positiveDegreeBranches β h.1 h.2.1 (proximity2 β hβ).2.1)
  have B : ∀ β ∈ S.nodeSupport2, (S.other4 β).1 ∈ T → ∃ p, M.IsRegularLocalData β p := fun β hβ h =>
    (hT L Ω F t hB X b S M hM β hβ).1 (hL.small _ h).1
  choose! p p' c h1 h2 h3 h4 h5 using A
  choose! q hq using B
  have lt : ∀ β ∈ s, b.1 (c β) < 1 := fun β hβ => (negLog_pos_iff ((map_ne_zero _).mpr (h3 β hβ))).mp (by
    rw [h4 β hβ]
    exact add_pos ((K.coord L Ω F t hB X b S M hM β).2.2.2 (Finset.mem_filter.mp hβ).1).1
      ((K.coord L Ω F t hB X b S M hM _).2.2.2 (Finset.mem_filter.mp (proximity2 β hβ).1).1).1)
  refine ⟨fun β => if β ∈ r then p β else if β ∈ s then p' (S.proximity2 β) else q β, fun β hβ hBetaS => ?_⟩
  by_cases hs : β ∈ s
  · obtain ⟨f1, -, hMem154⟩ := proximity2 β hs
    by_cases h : β ∈ r
    · simp only [if_pos h, if_neg ((r1 β hs).mp h), if_pos f1, hMem154]
      exact ⟨h1 β hs, fun _ => ⟨c β, h3 β hs, lt β hs, h4 β hs, h5 β hs⟩⟩
    · simp only [if_neg h, if_pos hs, if_pos (not_not.mp ((r1 β hs).not.mp h))]
      refine ⟨by simpa only [hMem154] using h2 _ f1, fun _ => ⟨c _, h3 _ f1, lt _ f1, ?_, (mul_comm _ _).trans (h5 _ f1)⟩⟩
      rw [h4 _ f1, GaussianRayAgreement.branchLengthPairSum, GaussianRayAgreement.branchLengthPairSum, hMem154, add_comm]
  · simp only [if_neg hs, if_neg fun h => hs (hr h)]
    refine ⟨hq β hβ hBetaS, fun hf => (hs (Finset.mem_filter.mpr ⟨hβ, hBetaS, ((hL.small _ hBetaS).2.resolve_left ?_)⟩)).elim⟩
    intro h1
    unfold NodalConfiguration.proximity2 at hf
    split_ifs at hf with h
    · obtain ⟨γ, g1, g2, hNotMem⟩ := h
      exact g2 (S.swap_injective2 (Finset.card_le_one.mp h1.le _ (Finset.mem_filter.mpr ⟨S.swap_mem_branches_iff.mpr g1, hNotMem⟩) _
        (Finset.mem_filter.mpr ⟨S.swap_mem_branches_iff.mpr hβ, rfl⟩)))
    · exact hf rfl

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
