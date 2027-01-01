import Foundations.Section

/-! Finite blocks of bounded quantifiers in the frozen syntax. -/
namespace UniversalDet.Foundations.Block
noncomputable section
variable {ι α : Type} {n : ℕ}

def Code (R : Z → (α → Z) → (ι → Z) → Prop) :=
  ∀ {β : Type} (f : α → β) (g : ι → β), Expressible (fun M v => R M (v ∘ f) (v ∘ g))

theorem change {P Q : Z → (α → Z) → Prop} (h : Expressible P)
    (eq : ∀ M v, P M v ↔ Q M v) : Expressible Q := by
  rwa [show Q = P from (funext (fun M => funext (fun v => propext (eq M v)))).symm]

theorem fin {R : Z → (α → Z) → (Fin n → Z) → Prop} (c : Code R) (a : α) :
    Expressible (fun M v => ∃ u, InModel (v a) u ∧ R M v u) := by
  induction n generalizing α with
  | zero =>
    refine change (c id Fin.elim0) ?_
    intro M v
    refine ⟨fun h => ⟨_,fun i => i.elim0,h⟩,?_⟩
    rintro ⟨u,_,h⟩
    rwa [show v ∘ Fin.elim0 = u from funext fun i => i.elim0]
  | succ n ih =>
    let T := fun (M : Z) (v : Option α → Z) (u : Fin n → Z) =>
      R M (v ∘ some) (Fin.cases (v none) u)
    have t : Code T := by
      intro β f g
      refine change (c (f ∘ some) (Fin.cases (f none) g)) ?_
      intro M v
      have eq : v ∘ (Fin.cases (f none) g : Fin (n+1) → β) =
          Fin.cases (v (f none)) (v ∘ g) := by funext i; cases i using Fin.cases <;> rfl
      rw [eq]
      rfl
    have b : Expressible (fun M (v : α → Z) =>
        ∃ x ∈ v a, ∃ u : Fin n → Z, InModel (v a) u ∧ R M v (Fin.cases x u)) := by
      apply Expressible.bounded
      exact ih t (some a)
    refine change b ?_
    intro M v
    constructor
    · rintro ⟨x,hx,u,hu,h⟩
      refine ⟨_,?_,h⟩
      intro i
      cases i using Fin.cases with
      | zero => exact hx
      | succ j => exact hu j
    rintro ⟨u,hu,h⟩
    refine ⟨_,hu 0,u ∘ Fin.succ,fun i => hu _,?_⟩
    rwa [show (Fin.cases (u 0) (u ∘ Fin.succ) : Fin (n+1) → Z) = u from
      funext (fun i => by cases i using Fin.cases <;> rfl)]

theorem exists_tuple [Fintype ι] {R : Z → (α → Z) → (ι → Z) → Prop}
    (c : Code R) (a : α) : Expressible (fun M v => ∃ u, InModel (v a) u ∧ R M v u) := by
  let e := Fintype.equivFin ι
  let T := fun M v (u : Fin (Fintype.card ι) → Z) => R M v (u ∘ e)
  have t : Code T := fun f g => c f (g ∘ e)
  refine change (fin t a) ?_
  intro M v
  constructor
  · rintro ⟨u,hu,h⟩
    exact ⟨u ∘ e,fun i => hu _,h⟩
  rintro ⟨u,hu,h⟩
  refine ⟨u ∘ e.symm,fun i => hu _,?_⟩
  unfold T
  rwa [show (u ∘ e.symm) ∘ e = u from funext fun i => congrArg u (e.symm_apply_apply i)]

theorem all_tuple [Fintype ι] {R : Z → (α → Z) → (ι → Z) → Prop}
    (c : Code R) (a : α) : Expressible (fun M v => ∀ u, InModel (v a) u → R M v u) := by
  have d : Code (fun M v u => ¬ R M v u) := fun f g => (c f g).neg
  exact change (exists_tuple (R := fun M v u => ¬ R M v u) d a).neg fun _ _ => by simp

end
end UniversalDet.Foundations.Block
