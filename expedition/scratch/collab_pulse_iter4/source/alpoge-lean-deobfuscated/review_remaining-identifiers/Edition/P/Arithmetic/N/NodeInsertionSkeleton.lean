/- Reading edition
Defines the partner involution on a configuration enlarged by gadget components, proves
injectivity and disjointness of old and gadget places, and builds the inserted skeleton
-/

import P.Arithmetic.S.SemistableReductionStepStatements

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F]

def insertedPartner (S : NodalConfiguration L) (E : Finset S.ComponentPlace) (C : E → ReductionChart L Ω F) :
    (Σ i, Place5 L (S.extendedField C i)) → Σ i, Place5 L (S.extendedField C i)
  | ⟨.inl i, P⟩ =>
    if h : (⟨i, P⟩ : S.ComponentPlace) ∈ E then S.insertedLinePlace C ⟨⟨i, P⟩, h⟩ none
    else if h' : S.other4 ⟨i, P⟩ ∈ E then S.insertedLinePlace C ⟨S.other4 ⟨i, P⟩, h'⟩ (some 0)
    else S.includeDirections C (S.other4 ⟨i, P⟩)
  | ⟨.inr e, P⟩ =>
    if P = (C e).pt none then S.includeDirections C e.1
    else if P = (C e).pt (some 0) then S.includeDirections C (S.other4 e.1)
    else ⟨.inr e, P⟩

section
variable (S : NodalConfiguration L) (E : Finset S.ComponentPlace) (C : E → ReductionChart L Ω F)

theorem insertedPartner_primary (β : S.ComponentPlace) : insertedPartner S E C (S.includeDirections C β) =
    if h : β ∈ E then S.insertedLinePlace C ⟨β, h⟩ none
    else if h' : S.other4 β ∈ E then S.insertedLinePlace C ⟨S.other4 β, h'⟩ (some 0)
    else S.includeDirections C (S.other4 β) := rfl

theorem insertedPartner_gadget (e : E) (l : Option L) : insertedPartner S E C (S.insertedLinePlace C e l) =
    if (C e).pt l = (C e).pt none then S.includeDirections C e.1
    else if (C e).pt l = (C e).pt (some 0) then S.includeDirections C (S.other4 e.1)
    else S.insertedLinePlace C e l := rfl

def toOldPlace : (Σ i, Place5 L (S.extendedField C i)) → Option S.ComponentPlace
  | ⟨.inl i, P⟩ => some ⟨i, P⟩
  | ⟨.inr _, _⟩ => none

def toGadgetPlace : (Σ i, Place5 L (S.extendedField C i)) → Option (Σ e : E, Place5 L (C e).K)
  | ⟨.inl _, _⟩ => none
  | ⟨.inr e, P⟩ => some ⟨e, P⟩

theorem primary_injective2 {β β' : S.ComponentPlace} (h : S.includeDirections C β = S.includeDirections C β') : β = β' := by
  have := congrArg (toOldPlace S E C) h
  simpa [toOldPlace, NodalConfiguration.includeDirections] using this

theorem gadget_injective {e e' : E} {l l' : Option L} (h : S.insertedLinePlace C e l = S.insertedLinePlace C e' l') : e = e' ∧ l = l' := by
  have h1 := congrArg (toGadgetPlace S E C) h
  simp only [toGadgetPlace, NodalConfiguration.insertedLinePlace, Option.some.injEq] at h1
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h1
  exact ⟨rfl, (C e).line.bij.1 (eq_of_heq h2)⟩

theorem primary_ne_gadget (β : S.ComponentPlace) (e : E) (l : Option L) : S.includeDirections C β ≠ S.insertedLinePlace C e l := by
  intro h
  have := congrArg (toOldPlace S E C) h
  simp [toOldPlace, NodalConfiguration.includeDirections, NodalConfiguration.insertedLinePlace] at this

theorem primary_fst (β : S.ComponentPlace) : (S.includeDirections C β).1 = .inl β.1 := rfl
theorem gadget_fst (e : E) (l : Option L) : (S.insertedLinePlace C e l).1 = .inr e := rfl

end

theorem mem_branches_iff_partner_ne_self (S : NodalConfiguration L) (β : S.ComponentPlace) : β ∈ S.nodeSupport2 ↔ S.other4 β ≠ β := by
  simp [NodalConfiguration.nodeSupport2]

theorem insertion_skeleton_exists : InsertionSkeletonStep := by
  intro L Ω F _ _ _ _ S E C hE
  have hPtInj : ∀ e : E, Function.Injective (C e).pt := fun e => (C e).line.bij.1
  have hPtNe : ∀ e : E, (C e).pt (some 0) ≠ (C e).pt none := fun e h => by simpa using hPtInj e h
  have hEquivNotMem : ∀ e : E, S.other4 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have hPrimNone : ∀ e : E, insertedPartner S E C (S.insertedLinePlace C e none) = S.includeDirections C e.1 := by
    intro e; rw [insertedPartner_gadget]; simp
  have hSectionEq : ∀ e : E, insertedPartner S E C (S.insertedLinePlace C e (some 0)) = S.includeDirections C (S.other4 e.1) := by
    intro e; rw [insertedPartner_gadget]; simp [hPtNe e]
  have hPrimSome : ∀ (e : E) l, l ≠ 0 → insertedPartner S E C (S.insertedLinePlace C e (some l)) = S.insertedLinePlace C e (some l) := by
    intro e l hl; rw [insertedPartner_gadget]
    have h1 : (C e).pt (some l) ≠ (C e).pt none := fun h => by simpa using hPtInj e h
    have h2 : (C e).pt (some l) ≠ (C e).pt (some 0) := fun h => hl (by simpa using hPtInj e h)
    simp [h1, h2]
  have hMemE3 : ∀ β (h : β ∈ E), insertedPartner S E C (S.includeDirections C β) = S.insertedLinePlace C ⟨β, h⟩ none := by
    intro β h; rw [insertedPartner_primary]; simp [h]
  have hShiftMem4 : ∀ β, β ∉ E → ∀ h' : S.other4 β ∈ E, insertedPartner S E C (S.includeDirections C β) = S.insertedLinePlace C ⟨S.other4 β, h'⟩ (some 0) := by
    intro β h h'; rw [insertedPartner_primary]; simp [h, h']
  have hNotMem21 : ∀ β, β ∉ E → S.other4 β ∉ E → insertedPartner S E C (S.includeDirections C β) = S.includeDirections C (S.other4 β) := by
    intro β h h'; rw [insertedPartner_primary]; simp [h, h']
  have cases : ∀ β' : Σ i, Place5 L (S.extendedField C i), (∃ β, β' = S.includeDirections C β) ∨ ∃ e l, β' = S.insertedLinePlace C e l := by
    rintro ⟨i | e, P⟩
    · exact Or.inl ⟨⟨i, P⟩, rfl⟩
    · obtain ⟨l, hl⟩ := (C e).line.bij.2 P
      exact Or.inr ⟨e, l, by rw [NodalConfiguration.insertedLinePlace, hl]⟩
  have hCases : ∀ (e : E) (l : Option L), l = none ∨ l = some 0 ∨ ∃ l', l = some l' ∧ l' ≠ 0 := by
    intro e l
    rcases l with _ | l'
    · exact Or.inl rfl
    · by_cases h : l' = 0
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr ⟨l', rfl, h⟩)
  refine ⟨⟨insertedPartner S E C, ?_, ?_, ?_, hNotMem21, fun e => hMemE3 e.1 e.2, ?_, hPrimSome⟩⟩
  · intro β'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · by_cases h : β ∈ E
      · rw [hMemE3 β h, hPrimNone]
      · by_cases h' : S.other4 β ∈ E
        · rw [hShiftMem4 β h h', hSectionEq, S.mapEq]
        · rw [hNotMem21 β h h', hNotMem21 _ h' (by rwa [S.mapEq]), S.mapEq]
    · rcases hCases e l with rfl | rfl | ⟨l', rfl, hl⟩
      · rw [hPrimNone, hMemE3 e.1 e.2]
      · rw [hSectionEq, hShiftMem4 _ (hEquivNotMem e) (by rw [S.mapEq]; exact e.2)]
        simp only [S.mapEq]
      · rw [hPrimSome e l' hl, hPrimSome e l' hl]
  · apply Set.Finite.subset ((S.fin.image (S.includeDirections C)).union
      (Set.finite_range fun p : E × Bool => S.insertedLinePlace C p.1 (if p.2 then none else some 0)))
    intro β' hβ'
    simp only [Set.mem_setOf_eq] at hβ'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · left
      refine ⟨β, ?_, rfl⟩
      show S.other4 β ≠ β
      intro hb
      by_cases h : β ∈ E
      · exact (hE β h).2 (by rwa [hb])
      · exact hβ' (by rw [hNotMem21 β h (by rwa [hb]), hb])
    · right
      rcases hCases e l with rfl | rfl | ⟨l', rfl, hl⟩
      · exact ⟨(e, true), rfl⟩
      · exact ⟨(e, false), rfl⟩
      · exact (hβ' (hPrimSome e l' hl)).elim
  · intro β' hβ'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · by_cases h : β ∈ E
      · rw [hMemE3 β h, gadget_fst, primary_fst]; simp
      · by_cases h' : S.other4 β ∈ E
        · rw [hShiftMem4 β h h', gadget_fst, primary_fst]; simp
        · rw [hNotMem21 β h h'] at hβ' ⊢
          rw [primary_fst, primary_fst]
          have hb : S.other4 β ≠ β := fun hb => hβ' (by rw [hb])
          have := S.other β hb
          intro h2; exact this (Sum.inl_injective h2)
    · rcases hCases e l with rfl | rfl | ⟨l', rfl, hl⟩
      · rw [hPrimNone, gadget_fst, primary_fst]; simp
      · rw [hSectionEq, gadget_fst, primary_fst]; simp
      · exact (hβ' (hPrimSome e l' hl)).elim
  · intro e
    have := hShiftMem4 (S.other4 e.1) (hEquivNotMem e) (by rw [S.mapEq]; exact e.2)
    rw [this]
    simp only [S.mapEq]

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
