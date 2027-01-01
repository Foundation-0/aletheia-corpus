import Goldberg.BooleanText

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

theorem Reading.flag {g : Z → Z} (h : Reading φ z (alphabet D) M X g) (m : ModelsZF D)
    (s : X ⊆ Cantor D) (c : NameClosed D X) (r : Unpacks D M X)
    (ψ : Form (Fin n)) (a : InModel X uₙ) :
    g (markedName D (flagWord D ψ uₙ) (stack D uₙ)) =
      if Holds M ψ (g ∘ uₙ) then X else z := by
  have o := h.first
  rw [h.alphabet_seed] at o
  have j := stack_in c a
  have k := marked_in c (flagWord D ψ uₙ) j
  have p := h.alphabet_definition k
  refine p.identical ?_
  change NamesOne M (guaranteed (wording D (markedName D (flagWord D ψ uₙ) (stack D uₙ)))) _ _
  rw [wording_marked m (s j)]
  apply NamesOne.guaranteed
  refine ⟨p.1,?_,fun y b => ?_⟩
  · split
    · exact o.seed
    exact o.trans _ o.seed o.input
  have q := combined_iff (ψ := flagText ψ) (Fₙ := (alphabet D).naming ∘ uₙ)
    (vₙ := g ∘ uₙ) o.trans c (o.trans _ o.seed) r a
    (fun j => h.alphabet_definition (a j)) rfl p.1 b
  exact q.trans (flag_iff ψ)

theorem Reading.table {g : Z → Z} (h : Reading φ z (alphabet D) M X g) (m : ModelsZF D)
    (s : X ⊆ Cantor D) (c : NameClosed D X) (r : Unpacks D M X)
    (e : ∀ x ∈ X, ∀ y ∈ X, pair x y ∈ R ↔ g y ∈ g x) :
    CheckTable (flagKey D) X R M g := by
  have i := signet_in c 1
  have v : g (signet D 1) = z :=
    (h.alphabet_definition i).identical (signet_names m (h.alphabet_definition i).1 1)
  have b := h.first.input
  rw [h.alphabet_seed] at b
  intro n u a ψ
  obtain ⟨j,k⟩ := flag_simple D _ s c n u a ψ
  refine ⟨j,k,?_⟩
  rw [e _ j _ k,flagKey,left_pair,right_pair,v,h.flag m s c r ψ a]
  split
  · exact iff_of_true (by assumption) b
  exact iff_of_false (by assumption) (mem_irrefl _)
end
end VerificationMaster.Goldberg
