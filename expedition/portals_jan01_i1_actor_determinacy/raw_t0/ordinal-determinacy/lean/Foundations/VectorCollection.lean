import Foundations.Vectors

/-! Collection for a definable relation with any finite tuple from a
single set as its left argument. Works without choice in the model. -/
namespace UniversalDet.Foundations.Block
noncomputable section
open ZFSet
variable {M A B : Z} {α ι : Type} {n : ℕ}

abbrev Predicate (α ι : Type) := Z → (α → Z) → (ι → Z) → Z → Prop

def Described (P : Predicate α ι) :=
  ∀ {β : Type} (f : α → β) (g : ι → β) (y : β),
    Expressible (fun M v => P M (v ∘ f) (v ∘ g) (v y))

def Collects (P : Predicate α ι) (M : Z) (v : α → Z) (A B : Z) :=
  ∀ u, InModel A u → (∃ y ∈ M, P M v u y) → ∃ y ∈ B, P M v u y

theorem collects_code [Fintype ι] {P : Predicate α ι} (c : Described P)
    {β : Type} (f : α → β) (a b : β) :
    Expressible (fun M v => Collects P M (v ∘ f) (v a) (v b)) := by
  apply all_tuple (R := fun M v u => (∃ y ∈ M, P M (v ∘ f) u y) → ∃ y ∈ v b, P M (v ∘ f) u y)
  intro γ l g
  apply Expressible.impl
  · apply Expressible.bound
    exact c (some ∘ l ∘ f) (some ∘ g) none
  apply Expressible.bounded
  exact c (some ∘ l ∘ f) (some ∘ g) none

theorem collection_fin [Fintype α] {P : Predicate α (Fin n)}
    (m : ModelsZF M) (ha : A ∈ M) (c : Described P) {v : α → Z} (hv : InModel M v) :
    ∃ B ∈ M, Collects P M v A B := by
  induction n generalizing α with
  | zero =>
    by_cases h : ∃ y ∈ M, P M v Fin.elim0 y
    · obtain ⟨y,hy,k⟩ := h
      refine ⟨_,m.pair _ hy _ hy,fun u _ _ => ⟨_,mem_pair.mpr (.inl rfl),?_⟩⟩
      rwa [show u = Fin.elim0 from funext fun i => i.elim0]
    refine ⟨_,m.empty,fun u _ t => ?_⟩
    rw [show u = Fin.elim0 from funext fun i => i.elim0] at t
    exact (h t).elim
  | succ n ih =>
    let Q : Predicate (Option α) (Fin n) := fun M v u =>
      P M (v ∘ some) (Fin.cases (v none) u)
    have q : Described Q := by
      intro β f g y
      refine change (c (f ∘ some) (Fin.cases (f none) g) y) ?_
      intro W r
      rw [show r ∘ (Fin.cases (f none) g : Fin (n+1) → β) = Fin.cases (r (f none)) (r ∘ g)
        from funext fun i => by cases i using Fin.cases <;> rfl]
      rfl
    let T : Forcing.Binary (Option α) := fun M w x y =>
      Collects Q M (bindVar x (w ∘ some)) (w none) y
    have t : Forcing.Definable T := by
      intro β f x y
      refine change (collects_code (P := Q) q ((fun i => Option.elim i x (f ∘ some))) (f none) y) ?_
      intro W r
      rw [show r ∘ (fun i => Option.elim i x (f ∘ some)) = bindVar (r x) ((r ∘ f) ∘ some) from
        funext fun i => by cases i <;> rfl]
      rfl
    have v' : InModel M (bindVar A v) := by rintro (_|i); exact ha; exact hv i
    obtain ⟨U,hu,k⟩ := Forcing.collection m ha (T := T) t v'
    refine ⟨_,m.union _ hu,?_⟩
    intro u h e
    have a : InModel M (bindVar (u 0) v) := by
      rintro (_|i)
      · exact m.trans _ ha (h 0)
      exact hv i
    obtain ⟨B,hb,d⟩ := k _ (h 0) (ih (P := Q) q a)
    have eq : (Fin.cases (u 0) (u ∘ Fin.succ) : Fin (n+1) → Z) = u :=
      funext fun i => by cases i using Fin.cases <;> rfl
    have w : (∃ y ∈ M, P M v u y) → ∃ y ∈ B, P M v u y := by
      have l := d (u ∘ Fin.succ) (fun i => h _)
      change (∃ y ∈ M, P M v (Fin.cases (u 0) (u ∘ Fin.succ)) y) →
        ∃ y ∈ B, P M v (Fin.cases (u 0) (u ∘ Fin.succ)) y at l
      rwa [eq] at l
    obtain ⟨y,hy,r⟩ := w e
    exact ⟨_,mem_sUnion_of_mem hy hb,r⟩

theorem collection [Fintype α] [Fintype ι] {P : Predicate α ι}
    (m : ModelsZF M) (ha : A ∈ M) (c : Described P) {v : α → Z} (hv : InModel M v) :
    ∃ B ∈ M, Collects P M v A B := by
  let e := Fintype.equivFin ι
  let Q : Predicate α (Fin (Fintype.card ι)) := fun M v u => P M v (u ∘ e)
  have q : Described Q := fun f g => c f (g ∘ e)
  obtain ⟨B,hb,d⟩ := collection_fin (P := Q) m ha q hv
  refine ⟨_,hb,?_⟩
  intro u hu
  have h := d (u ∘ e.symm) (fun i => hu _)
  unfold Q at h
  rwa [show (u ∘ e.symm) ∘ e = u from funext fun i => congrArg u (e.symm_apply_apply i)] at h

end
end UniversalDet.Foundations.Block
