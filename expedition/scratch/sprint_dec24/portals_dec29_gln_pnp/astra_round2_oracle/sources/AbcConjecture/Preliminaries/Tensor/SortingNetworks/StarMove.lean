module
public import AbcConjecture.Preliminaries.Tensor.SortingNetworks.NormalizedStates
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace SortingNetworks
open Finset SpectralPoints
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
variable {D Sy X : Type} [Fintype D] [Fintype Sy]

abbrev StarLabel (D Sy : Type) := (Bool × D × D) ⊕ Sy
abbrev Gd (D Sy : Type) := D × D × D × Sy
abbrev StarMoveIndex (D Sy : Type) := {k : D × StarLabel D Sy × StarLabel D Sy // ¬ (k.2.1.isLeft ∧ k.2.2.isRight)}
def e0 (g : Gd D Sy) : D × StarLabel D Sy × StarLabel D Sy := (g.2.1, .inl (false, g.1, g.2.2.1), .inr g.2.2.2)
def e1 (g : Gd D Sy) : D × StarLabel D Sy × StarLabel D Sy := (g.1, .inl (true, g.2.1, g.2.2.1), .inr g.2.2.2)
lemma kinds_bij : (Sum.elim Subtype.val (Sum.elim e0 e1) :
    StarMoveIndex D Sy ⊕ Gd D Sy ⊕ Gd D Sy → D × StarLabel D Sy × StarLabel D Sy).Bijective := by
  constructor
  · rintro (⟨a, ha⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) (⟨a', ha'⟩ | ⟨a', b', c', d'⟩ | ⟨a', b', c', d'⟩) h <;>
      simp [e0, e1] at h ⊢ <;> grind
  · rintro ⟨k, ⟨_ | _, t, u⟩ | a, b | b⟩
    exacts [⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inr (.inl (t, k, u, b)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩,
      ⟨.inr (.inr (k, t, u, b)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩]

def swapStarLabel : Bool → StarLabel D Sy → StarLabel D Sy
  | true, .inl (s, t, u) => .inl (s, u, t)
  | _, l => l
@[simp] lemma swap_swap_starLabel (b) (l : StarLabel D Sy) : swapStarLabel b (swapStarLabel b l) = l := by cases b <;> rcases l with ⟨s, t, u⟩ | _ <;> rfl
@[simp] lemma swap_inr_starLabel (b) (l : Sy) : swapStarLabel (D := D) b (.inr l) = .inr l := by cases b <;> rfl
def starMoveMap (b b' : Bool) (k : StarMoveIndex D Sy) : StarMoveIndex D Sy := ⟨(k.1.1, swapStarLabel b k.1.2.1, swapStarLabel b' k.1.2.2), by
  rcases k with ⟨⟨k, ⟨s, t, u⟩ | a, ⟨s', t', u'⟩ | a'⟩, h⟩ <;> cases b <;> cases b' <;> exact h⟩
lemma starMoveMap_involutive (b : Bool) (b' : D → Bool) : Function.Involutive fun k : StarMoveIndex D Sy => starMoveMap b (b' k.1.1) k :=
  fun k => by simp [starMoveMap]
def tg (π : D → Equiv.Perm X) : StarLabel D Sy → Equiv.Perm X := Sum.elim (fun l => π l.2.1) fun _ => 1
def gl (g : Gd D Sy) : Fin 4 → StarLabel D Sy := ![(e0 g).2.1, (e1 g).2.1, .inr g.2.2.2, .inr g.2.2.2]
def gp (π : D → Equiv.Perm X) (g : Gd D Sy) : Fin 4 → Equiv.Perm X := ![1, 1, π g.2.1, π g.1]

def vs (π : D → Equiv.Perm X) : StarMoveIndex D Sy ⊕ Gd D Sy → Bool → Equiv.Perm X :=
  Sum.elim (fun k b => cond b (tg π k.1.2.2 * π k.1.1) (tg π k.1.2.1)) fun g b => π (cond b g.2.1 g.1)

end
end SortingNetworks
