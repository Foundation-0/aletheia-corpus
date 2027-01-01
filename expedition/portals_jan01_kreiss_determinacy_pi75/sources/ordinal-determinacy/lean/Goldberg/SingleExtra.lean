import Goldberg.NamedTuple

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}

def Extra (R : Z → Prop) (a x : Z) := R x ∨ x = a

theorem replace_extra (h : Named M (Extra R₀ a) y)
    (p : b ∈ M) (r : R₀ b) :
    ∃ Q : Z → Z → Prop, (∀ (α : Type) (j k : α),
      Predicate M R₀ fun v => Q (v j) (v k)) ∧
      ∀ z ∈ M, Q a z ↔ z = y := by
  obtain ⟨_,n,ψ,f,u,l,d⟩ := h
  let w := fun i => if f i = a then b else f i
  have t (i) : Named M R₀ (w i) := by
    dsimp [w]
    split
    · exact Support.Names.atom p r
    next e => exact Support.Names.atom (u i) ((l i).resolve_right e)
  let replace := fun x (g : Fin n → Z) i => if f i = a then x else g i
  refine ⟨fun x z => Holds M ψ (bindVar z (replace x w)),?_,?_⟩
  · intro α i j
    apply named_pins (P := fun v g => Holds M ψ (bindVar (v j) (replace (v i) g))) _ t
    intro β q s
    let k := fun z => Option.elim z (q j) (fun m => if f m = a then q i else s m)
    have e (v : β → Z) :
        v ∘ k = bindVar (v (q j)) (replace (v (q i)) (v ∘ s)) := by
      funext z
      cases z with
      | none => rfl
      | some m =>
        change v (if f m = a then q i else s m) = if f m = a then v (q i) else v (s m)
        split <;> rfl
    have h := named_formula (R₀ := R₀) (M := M) ψ k
    simp_rw [e] at h
    exact h
  have e : replace a w = f := by
    funext i
    dsimp [replace,w]
    split
    · exact (by assumption : f i = a).symm
    · rfl
  change ∀ z ∈ M, Holds M ψ (bindVar z (replace a w)) ↔ z = y
  rw [e]
  exact d

theorem named_all {P : Z → (α → Z) → Prop}
    (h : Predicate M R₀ (fun v : Option α → Z => P (v none) (v ∘ some))) :
    Predicate M R₀ (fun v => ∀ x ∈ M, P x v) := by
  have t := named_neg (named_ex (p := fun x v => ¬ P x v) (named_neg h))
  simpa using t

theorem named_imp (h : Predicate M R₀ p₀) (k : Predicate M R₀ q₀) :
    Predicate M R₀ (fun v => p₀ v → q₀ v) := by
  simpa only [not_and,not_not] using named_neg (named_and h (named_neg k))

end
end VerificationMaster.Goldberg
