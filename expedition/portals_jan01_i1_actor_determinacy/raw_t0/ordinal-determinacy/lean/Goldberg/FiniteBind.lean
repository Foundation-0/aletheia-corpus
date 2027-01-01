import Goldberg.CofinalGame

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}
variable {E : Z → Z → Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary}
open Foundations Construct
variable {α β : Type} {d' : α → Z} {T' : Z}

theorem tuple_bind {n : ℕ} {P : (α → Z) → (Fin n → Z) → Prop} (i : α)
    (e : ∀ (β : Type) (j : α → β) (k : Fin n → β),
      Expressible (fun _ v => P (v ∘ j) (v ∘ k))) :
    Expressible (fun _ v => ∃ w, InModel (v i) w ∧ P v w) := by
  induction n generalizing α with
  | zero =>
    have h := e α id Fin.elim0
    have r : (fun _ : Z => fun v => ∃ w, InModel (v i) w ∧ P v w) =
        fun _ v => P (v ∘ id) (v ∘ Fin.elim0) := by
      funext _ v
      apply propext
      exact ⟨fun ⟨_,_,a⟩ => (Subsingleton.elim _ _ : _ = v ∘ Fin.elim0) ▸ a,
        fun a => ⟨_,fun j => Fin.elim0 j,a⟩⟩
    rw [r]; exact h
  | succ n ih =>
    let Q := fun (v : Option α → Z) w => P (v ∘ some) (Fin.cons (v none) w)
    have j : Expressible (fun _ (v : Option α → Z) =>
        ∃ w, InModel (v (some i)) w ∧ Q v w) := by
      apply ih (some i)
      intro β a b
      have t := e β (a ∘ some) (Fin.cons (a none) b)
      have eq (v : β → Z) : v ∘ Fin.cons (a none) b = Fin.cons (v (a none)) (v ∘ b) := by
        funext l
        refine Fin.cases ?_ (fun j => ?_) l
        · rfl
        simp
      simp_rw [eq] at t
      exact t
    have h := Expressible.bounded (R := fun _ (v : α → Z) x =>
      ∃ w, InModel (v i) w ∧ P v (Fin.cons x w)) i j
    have r (v : α → Z) : (∃ w, InModel (v i) w ∧ P v w) ↔
        ∃ x ∈ v i, ∃ w, InModel (v i) w ∧ P v (Fin.cons x w) := by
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
