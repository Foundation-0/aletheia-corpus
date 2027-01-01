import Goldberg.NameBundle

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

def tableLine (M X z T I H x : Z) (f : Fin n → Text) (v : Fin n → Z) :=
  ∀ j, ∃ r ∈ M, fetch (j.val+1) M x r ∧ Holds M (f j) (bindVar (v j) (frame X z T I H r))

theorem line_expr (x z t i h u : α) (f : Fin n → Text) (k : Fin n → α) :
    Expressible (fun M v => tableLine M (v x) (v z) (v t) (v i) (v h) (v u) f (v ∘ k)) := by
  unfold tableLine
  apply finite_conjunction x
  intro j
  apply Expressible.bound
  apply Expressible.conj (fetch_code _ _ _)
  let g : Option (Fin 6) → Option α :=
    fun j' => Option.elim j' (some (k j)) ![some x,some z,some t,some i,some h,none]
  have e (v : Option α → Z) : v ∘ g =
      bindVar (v (some (k j))) (frame (v (some x)) (v (some z)) (v (some t))
        (v (some i)) (v (some h)) (v none)) := by
    funext a
    cases a with
    | none => rfl
    | some l => fin_cases l <;> rfl
  have q := formula_expression (f j) g
  simp_rw [e] at q
  exact q

theorem line_iff (c : NameClosed D X) (t : X ⊆ M) (r : Unpacks D M X)
    (a : InModel X uₙ) (ψ : Text) {l : Fin n → Z}
    (v : InModel M vₙ) (q : ∀ j, NamesOne M (Fₙ j) (frame X z T I H (uₙ j)) (l j)) :
    tableLine M X z T I H (markedName D ψ (stack D uₙ)) Fₙ vₙ ↔ vₙ = l := by
  constructor
  · intro h
    funext j
    obtain ⟨y,i,g,b⟩ := h j
    have e := (fetch_marked c t r a j i ψ).mp g
    rw [e] at b
    exact ((q j).2.2 _ (v j)).mp b
  rintro rfl j
  exact ⟨_,t (a j),(fetch_marked c t r a j (t (a j)) ψ).mpr rfl,((q j).2.2 _ (v j)).mpr rfl⟩
end
end VerificationMaster.Goldberg
