import Goldberg.Lookup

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

variable {uₙ vₙ : Fin n → Z} {Fₙ : Fin n → Text}

abbrev MatrixForm (n : ℕ) := Form (Option (Fin 6 ⊕ Fin n))

def composed (f : Fin n → Text) (ψ : MatrixForm n) (M : Z) (v : Option (Fin 6) → Z) :=
  ∃ w, InModel M w ∧ tableLine M (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3))
    (v (some 4)) (v (some 5)) f w ∧ Holds M ψ (bindVar (v none) (Sum.elim (v ∘ some) w))

theorem composed_expression (f : Fin n → Text) (ψ : MatrixForm n) :
    Expressible (composed f ψ) := by
  unfold composed
  apply open_tuple
  intro β j k
  apply Expressible.conj (line_expr _ _ _ _ _ _ _ _)
  let l := fun i : Option (Fin 6 ⊕ Fin n) => Option.elim i (j none) (Sum.elim (j ∘ some) k)
  have e (v : β → Z) : v ∘ l = bindVar (v (j none)) (Sum.elim (v ∘ j ∘ some) (v ∘ k)) := by
    funext i
    rcases i with _|(_|_) <;> rfl
  have q := formula_expression ψ l
  simp_rw [e] at q
  exact q

def combineText (f : Fin n → Text) (ψ : MatrixForm n) : Text :=
  Classical.choose (composed_expression f ψ)

theorem combined_iff {ψ : MatrixForm n} (m : M.IsTransitive)
    (c : NameClosed D X) (t : X ⊆ M) (r : Unpacks D M X) (a : InModel X uₙ)
    (q : ∀ j, NamesOne M (Fₙ j) (frame X z T I H (uₙ j)) (vₙ j))
    (e : x = markedName D (combineText Fₙ ψ) (stack D uₙ))
    (v : InModel M (frame X z T I H x)) (b : y ∈ M) :
    Holds M (combineText Fₙ ψ) (bindVar y (frame X z T I H x)) ↔
      Holds M ψ (bindVar y (Sum.elim (frame X z T I H x) vₙ)) := by
  subst x
  apply (Classical.choose_spec (composed_expression Fₙ ψ) M m (fun _ => False) _
    (Limit.in_bind b v)).trans
  constructor
  · rintro ⟨w,k,h,j⟩
    obtain rfl := (line_iff c t r a (combineText Fₙ ψ) k q).mp h
    exact j
  intro j
  have k : InModel M vₙ := fun i => (q i).2.1
  exact ⟨_,k,(line_iff c t r a _ k q).mpr rfl,j⟩
end
end VerificationMaster.Goldberg
