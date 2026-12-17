/- Reading edition
Derives a conditional property by applying a reduction step to obtain new data with an
embedding, then controlling growth with an exponential-versus-Ackermann comparison.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem reduction_step_bound : BoundedTangentStep := by
  intro T hD L Ω F _ _ _ _ _ _ t hB X b S M hM U μ hMuMem μ1 h
  obtain ⟨S', M', e, h', p1, -, p2, hDrop⟩ := T.drop L Ω F t hB X b S M hM U h.dropCondition
  have out : ∀ i, e.ι i ∉ U := fun i => (p1 _).mpr ⟨i, rfl⟩
  obtain ⟨nd, dg⟩ := hD L Ω F S S' M M' e U h.two p2 out
  have sk := T.loc.skel L S
  have hSkel := T.loc.skel L S'
  have ou : ∀ β, (e.up β).1 ∉ U := fun β => e.fst β ▸ out _
  have hDegEq : ∀ β : S'.ComponentPlace, S'.d β.1 = S.d (e.up β).1 := fun β => by rw [e.fst, dg]
  have hS : S'.IsStableDegreeData := ⟨fun i => by rw [dg, ← e.genus2]; exact h.hFixed66 _, fun β hβ => by
    rw [hDegEq, hDegEq, p2]
    exact h.alt _ ((nd β).mp hβ) (ou β)⟩
  have hSwapMemIff : ∀ β ∈ S'.nodeSupport2, (S.other4 (e.up (S'.other4 β))).1 ∈ U ↔ (S.other4 (e.up β)).1 ∈ U := fun β hβ => by
    rw [p2, NodalConfiguration.next]
    split_ifs with h1
    · obtain ⟨f1, -, -, hBranchIff3⟩ := sk.2.2.2.1 _ ((nd β).mp hβ) (h.two _ h1)
      rw [(hBranchIff3 _ (S.swap_mem_branches_iff.mpr f1)).mpr (.inr rfl)]
    · rw [S.mapEq]
      exact iff_of_false (ou β) h1
  have en : ∀ β ∈ S'.positiveDegreeBranches, e.up β ∈ S.positiveDegreeBranches := fun β hβ => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    exact Finset.mem_filter.mpr ⟨(nd β).mp a1, hDegEq β ▸ a2⟩
  have ha : ∀ β ∈ S'.positiveDegreeBranches, S'.proximity2 β ∈ S'.positiveDegreeBranches ∧
      ((S.other4 (e.up β)).1 ∈ U ↔ (S.other4 (e.up (S'.proximity2 β))).1 ∉ U) := fun β hβ => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    obtain ⟨v2, e2⟩ := (hSkel.2.2.2.2.1 hS β a1).2 hβ
    obtain ⟨f1, f2, -, hBranchIff3⟩ := hSkel.2.2.2.1 β a1 v2
    have hSwapA := S'.swap_mem_branches_iff.mpr a1
    have hSwapF := S'.swap_mem_branches_iff.mpr f1
    refine ⟨e2, ?_⟩
    rw [← hSwapMemIff β a1, ← hSwapMemIff _ f1]
    refine h.one _ ((nd _).mp hSwapA) _ ((nd _).mp hSwapF) (fun h1 => f2 (S'.swap_injective2 (e.up.injective h1)).symm)
      (by rw [e.fst, e.fst, (hBranchIff3 _ hSwapF).mpr (.inr rfl)]) (ou _) ?_
    rw [← hDegEq]
    exact (hS.2 _ hSwapA).mpr (by rwa [S'.mapEq])
  refine ⟨S', M', S'.positiveDegreeBranches.filter fun β => (S.other4 (e.up β)).1 ∈ U, h', hS, ⟨Finset.filter_subset _ _, fun β hβ => ?_⟩,
    ⟨hMuMem, μ1⟩, fun β hβ => ?_⟩
  · simp only [Finset.mem_filter (s := S'.positiveDegreeBranches), hβ, (ha β hβ).1, true_and]
    exact (ha β hβ).2
  · obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hβ
    have a3 := (ha β a1).2.mp a2
    have l1 := h.len _ (en β a1)
    have hLen := h.len _ (en _ (ha β a1).1)
    have n1 := (Finset.mem_filter.mp a1).1
    rw [if_pos a2] at l1
    rw [if_neg a3] at hLen
    rw [hDrop _ (Finset.mem_filter.mp (ha β a1).1).1, if_neg a3, hDrop β n1, if_pos a2, GaussianRayAgreement.branchLengthPairSum]
    have := ((T.loc.coord L Ω F t hB X b S M hM _).2.2.2 (sk.2.2.2.1 _ ((nd β).mp n1) (h.two _ a2)).1).1
    exact ⟨hLen, by linarith⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
