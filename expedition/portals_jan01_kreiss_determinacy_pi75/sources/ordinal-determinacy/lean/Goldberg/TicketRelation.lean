import Goldberg.Priority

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

open SuslinSelect
variable {ψ : Form (Fin 2)} {ε : Bool}

def earlierEdge (U w o X p : Z) :=
  ∃ x ∈ X, ∃ y ∈ X, p = pair x y ∧ priority U w o X y x

def ticketEdges (D : Z) := (prod (Cantor D) (Cantor D)).sep
  (earlierEdge D omegaZ ∅ (Cantor D))

theorem ticketEdges_mem (m : ModelsZF D) : ticketEdges D ∈ D := by
  have a : Cantor D ∈ D := m.power _ m.omega_mem
  have e : Expressible (fun U (v : Option (Fin 3) → Z) =>
      earlierEdge U (v (some 0)) (v (some 1)) (v (some 2)) (v none)) := by
    unfold earlierEdge
    iterate 2 apply Expressible.bounded
    exact (Expressible.ordered _ _ _).conj (priority_code _ _ _ _ _)
  exact e.sep m (m.product a a) ![omegaZ,∅,Cantor D]
    (by intro i; fin_cases i; exact m.omega_mem; exact m.empty; exact a)

theorem ticketEdge_iff (m : ModelsZF D) (b : x ∈ Cantor D) (c : y ∈ Cantor D) :
    pair x y ∈ ticketEdges D ↔ precedes D y x := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,_,e,k⟩ := mem_sep.mp h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact (priority_iff m c b).mp k
  exact fun h => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨b,c⟩,_,b,_,c,rfl,(priority_iff m c b).mpr h⟩

theorem ticket.earlier (h : ticket D x T i) (q : ticket D y S j) :
    precedes D x y ↔ T ∈ S ∨ T = S ∧ i ∈ j := by
  constructor
  · rintro ⟨_,_,e,v⟩
    obtain ⟨rfl,rfl⟩ := h.unique e
    exact v _ _ q
  intro a
  refine ⟨_,_,h,?_⟩
  intro A b k
  obtain ⟨rfl,rfl⟩ := q.unique k
  exact a

theorem ticket.later (h : ticket D x T i) (q : ∀ S j, ¬ticket D y S j) :
    precedes D x y := ⟨_,_,h,fun S j u => (q S j u).elim⟩

end
end VerificationMaster.Goldberg
