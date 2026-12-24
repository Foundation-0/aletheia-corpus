/- Reading edition
Defines specialization and parameter maps for the model enlarged by inserted gadget
components and uses them to show an inserted model exists
-/

import P.Arithmetic.N.NodeInsertionSkeleton

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def insertedSpecialization {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (E : Finset S.ComponentPlace) (C : E → ReductionChart L Ω F) (x : Place5 Ω F) :
    Σ i, Place5 L (S.extendedField C i) :=
  if h : ∃ e : E, M.Over x e.1 then S.insertedLinePlace C h.choose ((C h.choose).τ x) else S.includeDirections C (M.sp x)

def insertedParameter {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (E : Finset S.ComponentPlace) (C : E → ReductionChart L Ω F) :
    (Σ i, Place5 L (S.extendedField C i)) → F
  | ⟨.inl i, P⟩ => M.par ⟨i, P⟩
  | ⟨.inr e, P⟩ => if P = (C e).pt none then (C e).z⁻¹
    else (C e).z - algebraMap Ω F (algebraMap L Ω ((Function.surjInv (C e).line.bij.2 P).getD 0))

theorem partner_injective (S : NodalConfiguration L) {β β' : S.ComponentPlace} (h : S.other4 β = S.other4 β') : β = β' := by
  rw [← S.mapEq β, h, S.mapEq]

theorem inserted_model_exists : InsertedModelStep := by
  intro L Ω F _ _ _ _ _ S E C hE I M
  have hPtInj : ∀ e : E, Function.Injective (C e).pt := fun e => (C e).line.bij.1
  have hEquivNotMem : ∀ e : E, S.other4 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have hOverCases : ∀ x (e : E) (β : S.ComponentPlace), M.Over x e.1 → M.Over x β → β = e.1 ∨ S.other4 β = e.1 := by
    intro x e β h h'
    unfold GaussianRayAgreement.Over at h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact Or.inl (h'.symm.trans h)
    · exact Or.inr (h'.symm.trans h)
    · exact Or.inr (by rw [← h', h, S.mapEq])
    · exact Or.inl (partner_injective S (h'.symm.trans h))
  have uniq : ∀ x (e e' : E), M.Over x e.1 → M.Over x e'.1 → e = e' := by
    intro x e e' h h'
    rcases hOverCases x e e'.1 h h' with h2 | h2
    · exact (Subtype.ext h2).symm
    · exact absurd (h2 ▸ e.2) (hEquivNotMem e')
  have hOverEq : ∀ x (e : E), M.Over x e.1 → insertedSpecialization M E C x = S.insertedLinePlace C e ((C e).τ x) := by
    intro x e h
    have hh : ∃ e : E, M.Over x e.1 := ⟨e, h⟩
    have he : hh.choose = e := uniq x _ _ hh.choose_spec h
    unfold insertedSpecialization
    rw [dif_pos hh]
    rw [he]
  have hAwayEq : ∀ x, (¬∃ e : E, M.Over x e.1) → insertedSpecialization M E C x = S.includeDirections C (M.sp x) := by
    intro x h
    unfold insertedSpecialization
    rw [dif_neg h]
  have hNoneEq2 : ∀ e : E, I.other4 (S.insertedLinePlace C e none) = S.includeDirections C e.1 := by
    intro e; rw [← I.head e, I.mapEq]
  have hSomeZeroEq : ∀ e : E, I.other4 (S.insertedLinePlace C e (some 0)) = S.includeDirections C (S.other4 e.1) := by
    intro e; rw [← I.tail e, I.mapEq]
  have cases : ∀ β' : Σ i, Place5 L (S.extendedField C i), (∃ β, β' = S.includeDirections C β) ∨ ∃ e l, β' = S.insertedLinePlace C e l := by
    rintro ⟨i | e, P⟩
    · exact Or.inl ⟨⟨i, P⟩, rfl⟩
    · obtain ⟨l, hl⟩ := (C e).line.bij.2 P
      exact Or.inr ⟨e, l, by rw [NodalConfiguration.insertedLinePlace, hl]⟩
  have hOptionCases : ∀ (l : Option L), l = none ∨ l = some 0 ∨ ∃ l', l = some l' ∧ l' ≠ 0 := by
    intro l
    rcases l with _ | l'
    · exact Or.inl rfl
    · by_cases h : l' = 0
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr ⟨l', rfl, h⟩)
  refine ⟨insertedSpecialization M E C, insertedParameter M E C, ⟨?_, ?_, fun β => rfl, fun e => ?_, fun e l => ?_, ⟨?_, ?_⟩, cases⟩⟩
  ·
    intro β h h' x
    show insertedSpecialization M E C x = S.includeDirections C β ∨ insertedSpecialization M E C x = I.other4 (S.includeDirections C β) ↔ _
    rw [I.keep β h h']
    by_cases hx : ∃ e : E, M.Over x e.1
    · obtain ⟨e, he⟩ := hx
      rw [hOverEq x e he]
      constructor
      · rintro (h2 | h2)
        · exact absurd h2.symm (primary_ne_gadget S E C _ _ _)
        · exact absurd h2.symm (primary_ne_gadget S E C _ _ _)
      · intro h2
        rcases hOverCases x e β he h2 with h3 | h3
        · exact absurd (h3 ▸ e.2) h
        · exact absurd (h3 ▸ e.2) h'
    · rw [hAwayEq x hx]
      constructor
      · rintro (h2 | h2)
        · exact Or.inl (primary_injective2 S E C h2)
        · exact Or.inr (primary_injective2 S E C h2)
      · rintro (h2 | h2)
        · exact Or.inl (by rw [h2])
        · exact Or.inr (by rw [h2])
  ·
    intro e l x
    show insertedSpecialization M E C x = S.insertedLinePlace C e l ∨ insertedSpecialization M E C x = I.other4 (S.insertedLinePlace C e l) ↔ _
    by_cases hx : ∃ e : E, M.Over x e.1
    · obtain ⟨e', heOver⟩ := hx
      rw [hOverEq x e' heOver]
      constructor
      · intro h2
        have main : S.insertedLinePlace C e' ((C e').τ x) = S.insertedLinePlace C e l → M.Over x e.1 ∧ (C e).τ x = l := by
          intro h3
          obtain ⟨rfl, h4⟩ := gadget_injective S E C h3
          exact ⟨heOver, h4⟩
        rcases h2 with h2 | h2
        · exact main h2
        · rcases hOptionCases l with rfl | rfl | ⟨l', rfl, hl⟩
          · rw [hNoneEq2] at h2; exact absurd h2.symm (primary_ne_gadget S E C _ _ _)
          · rw [hSomeZeroEq] at h2; exact absurd h2.symm (primary_ne_gadget S E C _ _ _)
          · rw [I.free e l' hl] at h2; exact main h2
      · rintro ⟨h2, h3⟩
        have := uniq x e' e heOver h2
        subst this
        exact Or.inl (by rw [h3])
    · rw [hAwayEq x hx]
      constructor
      · intro h2
        exfalso
        rcases h2 with h2 | h2
        · exact primary_ne_gadget S E C _ _ _ h2
        · rcases hOptionCases l with rfl | rfl | ⟨l', rfl, hl⟩
          · rw [hNoneEq2] at h2
            exact hx ⟨e, Or.inl (primary_injective2 S E C h2)⟩
          · rw [hSomeZeroEq] at h2
            exact hx ⟨e, Or.inr (primary_injective2 S E C h2)⟩
          · rw [I.free e l' hl] at h2
            exact primary_ne_gadget S E C _ _ _ h2
      · rintro ⟨h2, -⟩
        exact absurd ⟨e, h2⟩ hx
  ·
    show (if (C e).pt none = (C e).pt none then (C e).z⁻¹ else _) = _
    rw [if_pos rfl]
  ·
    show (if (C e).pt (some l) = (C e).pt none then (C e).z⁻¹ else _) = _
    have h1 : (C e).pt (some l) ≠ (C e).pt none := fun h => by simpa using hPtInj e h
    rw [if_neg h1]
    have h2 : Function.surjInv (C e).line.bij.2 ((C e).pt (some l)) = some l :=
      hPtInj e (Function.surjInv_eq (C e).line.bij.2 _)
    rw [h2]
    rfl
  ·
    intro β
    refine (mem_branches_iff_partner_ne_self I.toSkeleton _).trans ?_
    show I.other4 (S.includeDirections C β) ≠ S.includeDirections C β ↔ _
    rw [mem_branches_iff_partner_ne_self]
    by_cases h : β ∈ E
    · rw [I.head ⟨β, h⟩]
      have := (hE β h).1
      rw [mem_branches_iff_partner_ne_self] at this
      exact ⟨fun _ => this, fun _ h2 => primary_ne_gadget S E C _ _ _ h2.symm⟩
    · by_cases h' : S.other4 β ∈ E
      · have t := I.tail ⟨S.other4 β, h'⟩
        simp only [S.mapEq] at t
        rw [t]
        have := (hE _ h').1
        rw [mem_branches_iff_partner_ne_self, S.mapEq] at this
        exact ⟨fun _ h2 => this h2.symm, fun _ h2 => primary_ne_gadget S E C _ _ _ h2.symm⟩
      · rw [I.keep β h h']
        exact ⟨fun h2 h3 => h2 (by rw [h3]), fun h2 h3 => h2 (primary_injective2 S E C h3)⟩
  ·
    intro e l
    refine (mem_branches_iff_partner_ne_self I.toSkeleton _).trans ?_
    show I.other4 (S.insertedLinePlace C e l) ≠ S.insertedLinePlace C e l ↔ _
    rcases hOptionCases l with rfl | rfl | ⟨l', rfl, hl⟩
    · rw [hNoneEq2]
      simp only [true_or, iff_true]
      exact primary_ne_gadget S E C _ _ _
    · rw [hSomeZeroEq]
      simp only [or_true, iff_true]
      exact primary_ne_gadget S E C _ _ _
    · rw [I.free e l' hl]
      simp [hl]

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
