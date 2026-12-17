/- Reading edition
Shows that inserting nodes with split data yields a model whose tower data still satisfies
the reduction model axioms and the orthogonal core condition
-/

import P.Arithmetic.N.NodeInsertionSkeleton
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open scoped Classical

theorem insertion_preserves_reduction : InsertionReductionStep := by
  intro G K hMI hCReal L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE hEProp hAux
  have hEquivNotMem : ∀ e : E, S.other4 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have hc : ∀ e : E, c e.1 ≠ 0 := by
    intro e h0
    have := (hEProp e).lower_bound.2 (hE _ e.2).1
    rw [h0, map_zero] at this
    simp at this
  have hMidSpec := fun e : E => hMI L Ω F t hB X b S M hM e.1 (c e.1) (C e).m (hc e) (hEProp e).lower_bound (hEProp e).mid
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro (i | e) c0
    · exact hM.ext i c0
    · exact (hEProp e).verts.ext () c0
  · rintro (i | e) (i' | e') h
    · exact congrArg Sum.inl (hM.inj h)
    · exact absurd h.symm ((hMidSpec e').2.1 i)
    · exact absurd h ((hMidSpec e).2.1 i')
    · have h2 : M.IsMidValuation b.1 e'.1 (c e'.1) (C e).m := by
        have := (hEProp e').mid
        change (C e).m = (C e').m at h
        rw [h]
        exact this
      rcases (hMidSpec e).2.2.1 e'.1 (c e'.1) (hc e') (hEProp e').lower_bound h2 with h3 | h3
      · exact congrArg Sum.inr (Subtype.ext h3.symm)
      · exact absurd (h3 ▸ e'.2) (hEquivNotMem e)
  · rintro (i | e)
    · exact hM.mulLe i
    · exact (hEProp e).verts.mulLe ()
  · rintro (i | e)
    · exact hM.addLe i
    · exact (hEProp e).verts.addLe ()
  · rintro (i | e)
    · exact hM.chartRegular i
    · exact (hEProp e).verts.chartRegular ()
  · rintro (i | e)
    · exact hM.regularMem i
    · exact (hEProp e).verts.regularMem ()
  · rintro (i | e)
    · exact hM.evaluate3 i
    · exact (hEProp e).verts.evaluate3 ()
  · rintro (i | e)
    · exact hM.frame i
    · exact (hEProp e).verts.frame ()
  · intro w hw
    obtain ⟨β, hβ⟩ := hM.centre w hw
    have edge : ∀ e : E, (∀ a ∈ M.CoordPolynomial e.1, w a ≤ 1) → ∃ β' : I.toSkeleton.ComponentPlace, ∀ a ∈ (M.modelWithSpecializationAndParameters I sp p).CoordPolynomial β', w a ≤ 1 := by
      intro e he
      obtain ⟨l, hl⟩ := hCReal L Ω F t hB X b S M hM e.1 (hE _ e.2).1 (c e.1) (C e) (hEProp e) w hw he
      refine ⟨S.insertedLinePlace C e l, fun a ha => hl a (fun x hx hτ => ha.1 x ((hAux.cut e l x).2 ⟨hx, hτ⟩)) ha.2.1 ?_ ?_⟩
      · rintro rfl
        have k : I.toSkeleton.other4 (S.insertedLinePlace C e none) = S.includeDirections C e.1 := by
          show I.other4 (S.insertedLinePlace C e none) = S.includeDirections C e.1
          rw [← I.head e, I.mapEq]
        have := ha.2.2
        rw [k] at this
        exact this
      · rintro rfl
        have k : I.toSkeleton.other4 (S.insertedLinePlace C e (some 0)) = S.includeDirections C (S.other4 e.1) := by
          show I.other4 (S.insertedLinePlace C e (some 0)) = S.includeDirections C (S.other4 e.1)
          rw [← I.tail e, I.mapEq]
        have := ha.2.2
        rw [k] at this
        exact this
    by_cases h1 : β ∈ E
    · exact edge ⟨β, h1⟩ hβ
    · by_cases h2 : S.other4 β ∈ E
      · exact edge ⟨S.other4 β, h2⟩ (by rw [M.local_ring_swap_eq]; exact hβ)
      · refine ⟨S.includeDirections C β, fun a ha => hβ a ⟨fun x hx => ha.1 x ((hAux.keep β h1 h2 x).2 hx), ha.2.1, ?_⟩⟩
        have k : I.toSkeleton.other4 (S.includeDirections C β) = S.includeDirections C (S.other4 β) := I.keep β h1 h2
        have := ha.2.2
        rw [k] at this
        exact this

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
