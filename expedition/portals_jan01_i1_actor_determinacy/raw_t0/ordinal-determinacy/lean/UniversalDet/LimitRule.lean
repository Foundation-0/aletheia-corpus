import UniversalDet.IterationDC

/-!
# First-order rules with an arbitrary set parameter

R M z i F y proposes value y at index i, given the exact graph F of
the history below i and the parameter z. If the proposal has no unique
value in M, the totalized rule returns the empty set. No codomain bound
on the outputs of R is part of the definition.
-/
namespace UniversalDet.Recurrence
noncomputable section
open ZFSet Iteration

abbrev Rule := Z → Z → Z → Z → Z → Prop

def Code (R : Rule) : Prop :=
  ∀ {α : Type} (z i f y : α), Expressible (fun M v => R M (v z) (v i) (v f) (v y))

def Single (R : Rule) (M z i F y : Z) : Prop :=
  R M z i F y ∧ ∀ u ∈ M, R M z i F u → u = y

def Default (R : Rule) (M z i F y : Z) : Prop :=
  Single R M z i F y ∨ ((¬ ∃ u ∈ M, Single R M z i F u) ∧ ∀ x ∈ y, ¬ x = x)

def History (R : Rule) (M z I H : Z) : Prop :=
  ∃ X ∈ M, IsFunc I X H ∧
    ∀ i ∈ I, ∀ y ∈ X, pair i y ∈ H →
      ∃ F ∈ M, IsFunc i X F ∧ (∀ e ∈ F, e ∈ H) ∧ Default R M z i F y

def Value (R : Rule) (M z i y : Z) : Prop :=
  ∃ F ∈ M, History R M z i F ∧ Default R M z i F y

def Entry (R : Rule) (M z i p : Z) : Prop :=
  ∃ y ∈ M, Value R M z i y ∧ p = pair i y

variable {R : Rule} {M z i I F H x y : Z} {α : Type}

theorem single_code (c : Code R) (z i f y : α) :
    Expressible (fun M v => Single R M (v z) (v i) (v f) (v y)) := by
  unfold Single
  apply Expressible.conj
  · apply c
  apply Expressible.univ
  apply Expressible.impl
  · apply c
  · firstOrder

theorem default_code (c : Code R) : Code (Default R) := by
  intro α z i f y
  unfold Default
  apply Expressible.disj
  · apply single_code c
  apply Expressible.conj
  · apply Expressible.neg
    apply Expressible.bound
    apply single_code c
  · firstOrder

theorem history_code (c : Code R) (z i h : α) :
    Expressible (fun M v => History R M (v z) (v i) (v h)) := by
  unfold History
  apply Expressible.bound
  apply Expressible.conj
  · apply Expressible.mapping
  apply Expressible.boundedAll
  apply Expressible.boundedAll
  apply Expressible.impl
  · apply Expressible.link
  apply Expressible.bound
  apply Expressible.conj
  · apply Expressible.mapping
  apply Expressible.conj
  · firstOrder
  · apply default_code c

theorem value_code (c : Code R) (z i y : α) :
    Expressible (fun M v => Value R M (v z) (v i) (v y)) := by
  unfold Value
  apply Expressible.bound
  apply Expressible.conj
  · apply history_code c
  · apply default_code c

theorem entry_code (c : Code R) (z i p : α) :
    Expressible (fun M v => Entry R M (v z) (v i) (v p)) := by
  unfold Entry
  apply Expressible.bound
  apply Expressible.conj
  · apply value_code c
  · apply Expressible.ordered

theorem default_unique (hx : x ∈ M) (hy : y ∈ M)
    (a : Default R M z i F x) (b : Default R M z i F y) : x = y := by
  rcases a with a|⟨a,h⟩ <;> rcases b with b|⟨b,k⟩
  · exact b.2 x hx a.1
  · exact (b ⟨x,hx,a⟩).elim
  · exact (a ⟨y,hy,b⟩).elim
  · exact ZFSet.ext fun u => ⟨fun p => (h u p rfl).elim,fun p => (k u p rfl).elim⟩

theorem default_exists (m : ModelsZF M) : ∃ y ∈ M, Default R M z i F y := by
  by_cases h : ∃ y ∈ M, Single R M z i F y
  · obtain ⟨u,k,t⟩ := h
    exact ⟨u,k,.inl t⟩
  · exact ⟨∅,m.empty,.inr ⟨h,fun x p => (notMem_empty x p).elim⟩⟩

theorem step_of_unique (h : Default R M z i F y)
    (u : ∃! x, x ∈ M ∧ R M z i F x) : R M z i F y := by
  obtain ⟨x,⟨hx,r⟩,k⟩ := u
  exact (h.resolve_right fun a => a.1 ⟨x,hx,r,fun _ p q => k _ ⟨p,q⟩⟩).1

namespace History
variable (h : History R M z I H)
include h

theorem function : ∃ X ∈ M, IsFunc I X H := by
  obtain ⟨X,hx,fn,_⟩ := h
  exact ⟨X,hx,fn⟩

theorem unique : UniqueValues H := by
  obtain ⟨_,_,f⟩ := h.function
  exact isFunc_unique f

theorem entry (m : ModelsZF M) (hi : i ∈ I) : ∃ y ∈ M, pair i y ∈ H := by
  obtain ⟨_,hx,f⟩ := h.function
  obtain ⟨y,hp,_⟩ := f.2 _ hi
  exact ⟨y,m.trans _ hx (pair_mem_prod.mp (f.1 hp)).2,hp⟩

theorem entry_in (m : ModelsZF M) (e : pair i y ∈ H) : y ∈ M := by
  obtain ⟨_,hx,f⟩ := h.function
  exact m.trans _ hx (pair_mem_prod.mp (f.1 e)).2

theorem entry_dom (e : pair i y ∈ H) : i ∈ I := by
  obtain ⟨_,_,f⟩ := h.function
  exact (pair_mem_prod.mp (f.1 e)).1

theorem restrict (o : I.IsOrdinal) (hi : i ∈ I) :
    History R M z i (takeBelow i H) := by
  obtain ⟨X,hx,f,w⟩ := h
  refine ⟨X,hx,take_function f (o.isTransitive _ hi),?_⟩
  intro j hj y hy k
  obtain ⟨u,a,b,c,d⟩ := w _ (o.mem_trans hj hi) _ hy (take_pair.mp k).1
  refine ⟨u,a,b,?_,d⟩
  intro p hp
  obtain ⟨_,ij,_,_,rfl⟩ := mem_prod.mp (b.1 hp)
  exact take_pair.mpr ⟨c _ hp,(o.mem hi).mem_trans ij hj⟩

theorem step (e : pair i y ∈ H) : Default R M z i (takeBelow i H) y := by
  have u := h.unique
  obtain ⟨_,_,f,w⟩ := h
  obtain ⟨hi,hy⟩ := pair_mem_prod.mp (f.1 e)
  obtain ⟨g,_,k,s,r⟩ := w i hi y hy e
  have eq : takeBelow i H = g := by
    ext p
    constructor
    · intro hp
      unfold takeBelow filterPairs at hp
      obtain ⟨ph,j,v,rfl,hj⟩ := mem_sep.mp hp
      obtain ⟨x,hx,_⟩ := k.2 j hj
      rw [u ph (s _ hx)]
      exact hx
    · intro hp
      obtain ⟨_,a,_,_,rfl⟩ := mem_prod.mp (k.1 hp)
      exact take_pair.mpr ⟨s _ hp,a⟩
  rwa [eq]

theorem step_of_unique (e : pair i y ∈ H)
    (u : ∃! x, x ∈ M ∧ R M z i (takeBelow i H) x) :
    R M z i (takeBelow i H) y :=
  Recurrence.step_of_unique (h.step e) u

end History
end
end UniversalDet.Recurrence
