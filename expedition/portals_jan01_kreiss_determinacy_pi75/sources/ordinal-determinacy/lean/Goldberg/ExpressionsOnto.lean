import Goldberg.ComposeText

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

theorem Origin.anchor_line (o : Origin φ M X z T I H) (w : omegaZ ∈ X)
    (a : anchors X z T I H y) :
    ∃ u ∈ X, ∃ ψ : Text, NamesOne M ψ (frame X z T I H u) y := by
  have e (u) (j : u ∈ X) (k : Fin 6) :
      NamesOne M (pointText k) (frame X z T I H u) (frame X z T I H u k) :=
    ⟨o.frame_in j,o.frame_in j k,fun _ _ => Iff.rfl⟩
  rcases a with p|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,p,_,e _ p 5⟩
  · exact ⟨_,w,_,e _ w 0⟩
  · exact ⟨_,w,_,e _ w 1⟩
  · exact ⟨_,w,_,e _ w 2⟩
  · exact ⟨_,w,_,e _ w 3⟩
  exact ⟨_,w,_,e _ w 4⟩

def useLine (ψ : Form (Option (Fin n))) : MatrixForm n :=
  rename (Option.map Sum.inr) ψ

theorem line_satisfies (ψ : Form (Option (Fin n))) :
    Holds M (useLine ψ) (bindVar y (Sum.elim v₆ vₙ)) ↔ Holds M ψ (bindVar y vₙ) := by
  have e : bindVar y (Sum.elim v₆ vₙ) ∘ Option.map Sum.inr = bindVar y vₙ := by
    funext i; cases i <;> rfl
  rw [useLine,Holds,sat_rename,e]
  rfl

theorem Origin.speaks (o : Origin φ M (Cantor D) z T I H) (m : ModelsZF D) (a : M ∈ D)
    (r : Unpacks D M (Cantor D)) (b : y ∈ M) :
    ∃ x ∈ Cantor D, ev (assignment D M (Cantor D) z T I H) x = y := by
  have w : omegaZ ∈ Cantor D := mem_powers.mpr ⟨m.omega_mem,fun _ i => i⟩
  obtain ⟨_,n,ψ,v,_,u,q⟩ := o.all_named m a (cantor_transitive m) b
  choose g j f e using fun i => o.anchor_line w (u i)
  let h := combineText f (useLine ψ)
  let x := markedName D h (stack D g)
  have k := cantor_names m
  have l := stack_in k j
  have z' : x ∈ Cantor D := marked_in k h l
  refine ⟨x,z',(o.assignment_value m a z').identical ?_⟩
  change NamesOne M (guaranteed (wording D (markedName D h (stack D g)))) _ _
  rw [wording_marked m l h]
  apply NamesOne.guaranteed
  refine ⟨o.frame_in z',b,fun p i => ?_⟩
  have c := combined_iff (ψ := useLine ψ) o.trans k (o.trans _ o.seed) r j e rfl (o.frame_in z') i
  exact c.trans ((line_satisfies ψ).trans (q p i))
end
end VerificationMaster.Goldberg
