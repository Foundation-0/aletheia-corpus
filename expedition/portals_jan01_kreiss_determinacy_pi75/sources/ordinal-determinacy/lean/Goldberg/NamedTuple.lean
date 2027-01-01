import Goldberg.NamedPred

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}

theorem named_formula (ψ : Form β) (i : β → α) :
    Predicate M R₀ (fun v => Holds M ψ (v ∘ i)) := by
  refine ⟨Empty,inferInstance,Empty.elim,rename (Sum.inl ∘ i) ψ,
    fun j => j.elim,fun j => j.elim,?_⟩
  intro v _
  unfold Holds
  rw [sat_rename]
  rfl

theorem named_pins {P : (α → Z) → (Fin n → Z) → Prop} {f : Fin n → Z}
    (e : ∀ (β : Type) (i : α → β) (j : Fin n → β),
      Predicate M R₀ (fun v => P (v ∘ i) (v ∘ j)))
    (w : ∀ i, Named M R₀ (f i)) :
    Predicate M R₀ (fun v => P v f) := by
  induction n generalizing α with
  | zero =>
    have h := e α id Fin.elim0
    have r (v : α → Z) : v ∘ Fin.elim0 = f := Subsingleton.elim _ _
    simp_rw [r] at h
    exact h
  | succ n ih =>
    let Q := fun (v : Option α → Z) y => P (v ∘ some) (Fin.cons (v none) y)
    have h : Predicate M R₀ (fun v => Q v (Fin.tail f)) := by
      apply ih (f := Fin.tail f) (w := fun i => w i.succ)
      intro β a b
      have t := e β (a ∘ some) (Fin.cons (a none) b)
      have eq (v : β → Z) : v ∘ Fin.cons (a none) b = Fin.cons (v (a none)) (v ∘ b) := by
        funext l
        refine Fin.cases ?_ (fun j => ?_) l
        · rfl
        simp
      simp_rw [eq] at t
      exact t
    have t := Support.Names.fix h (w 0)
    change Predicate M R₀ (fun v => P v (Fin.cons (f 0) (Fin.tail f))) at t
    rwa [Fin.cons_self_tail] at t

theorem named_instance (ψ : Form (Option (Fin n))) {f : Fin n → Z}
    (w : ∀ i, Named M R₀ (f i)) (j : α) :
    Predicate M R₀ (fun v => Holds M ψ (bindVar (v j) f)) := by
  apply named_pins (P := fun v f => Holds M ψ (bindVar (v j) f)) _ w
  intro β a b
  have e (v : β → Z) :
      v ∘ (fun i => Option.elim i (a j) b) = bindVar (v (a j)) (v ∘ b) := by
    funext i; cases i <;> rfl
  have h := named_formula (R₀ := R₀) (M := M) ψ (fun i => Option.elim i (a j) b)
  simp_rw [e] at h
  exact h

end
end VerificationMaster.Goldberg
