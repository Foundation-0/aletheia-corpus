import Goldberg.Ample

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

open Literature.Game Literature.CodesAD
variable {v₆ : Fin 6 → Z} {p₆ : Form (Option (Fin 6))} {E₀ : Z → Prop}

theorem formula_expression (ψ : Form β) (i : β → α) :
    Expressible (fun M v => Holds M ψ (v ∘ i)) :=
  ⟨rename i (Forcing.erase ψ),fun _ _ _ _ _ =>
    (sat_rename _ _ _ _ _).trans (Forcing.erase_eq _ _ _ _)⟩

theorem finite_conjunction [Fintype β] {P : β → Z → (α → Z) → Prop}
    (i : α) (p : ∀ j, Expressible (P j)) :
    Expressible (fun U v => ∀ j, P j U v) := by
  simpa only [not_exists,not_not] using (finite_expression
    (P := fun j U v => ¬ P j U v) i (fun j => (p j).neg)).neg

theorem open_tuple {P : Z → (α → Z) → (Fin n → Z) → Prop}
    (e : ∀ (β : Type) (j : α → β) (k : Fin n → β),
      Expressible (fun M v => P M (v ∘ j) (v ∘ k))) :
    Expressible (fun M v => ∃ w, InModel M w ∧ P M v w) := by
  induction n generalizing α with
  | zero =>
    have h := e α id Fin.elim0
    have r : (fun M => fun v => ∃ w, InModel M w ∧ P M v w) =
        fun M v => P M (v ∘ id) (v ∘ Fin.elim0) := by
      funext M v
      apply propext
      exact ⟨fun ⟨_,_,a⟩ => (Subsingleton.elim _ _ : _ = v ∘ Fin.elim0) ▸ a,
        fun a => ⟨_,fun j => Fin.elim0 j,a⟩⟩
    rw [r]; exact h
  | succ n ih =>
    let Q := fun M (v : Option α → Z) w => P M (v ∘ some) (Fin.cons (v none) w)
    have j : Expressible (fun M (v : Option α → Z) => ∃ w, InModel M w ∧ Q M v w) := by
      apply ih
      intro β a b
      have t := e β (a ∘ some) (Fin.cons (a none) b)
      have eq (v : β → Z) : v ∘ Fin.cons (a none) b = Fin.cons (v (a none)) (v ∘ b) := by
        funext l
        refine Fin.cases ?_ (fun j => ?_) l
        · rfl
        simp
      simp_rw [eq] at t
      exact t
    have h := Expressible.bound (R := fun M (v : α → Z) x =>
      ∃ w, InModel M w ∧ P M v (Fin.cons x w)) j
    have r (M) (v : α → Z) : (∃ w, InModel M w ∧ P M v w) ↔
        ∃ x ∈ M, ∃ w, InModel M w ∧ P M v (Fin.cons x w) := by
      constructor
      · rintro ⟨w,t,r⟩
        refine ⟨_,t 0,Fin.tail w,fun j => t j.succ,?_⟩
        rwa [Fin.cons_self_tail]
      rintro ⟨x,a,w,t,r⟩
      refine ⟨_,?_,r⟩
      intro l
      refine Fin.cases ?_ (fun j => ?_) l
      · exact a
      simpa using t j
    simp_rw [r]
    exact h
end
end VerificationMaster.Goldberg
