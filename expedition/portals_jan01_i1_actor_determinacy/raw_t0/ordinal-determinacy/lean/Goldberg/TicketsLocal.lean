import Goldberg.Tickets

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

def seenTicket (U w o X x T i : Z) :=
  ∃ p ∈ X, columnAt 1 U x p ∧ allowed 2 U w o p ∧
  ∃ v ∈ X, columnAt 2 U x v ∧ ∃ z ∈ X, columnAt 1 U v z ∧ ∃ y ∈ X, columnAt 2 U v y ∧
  ∃ M ∈ U, ∃ I ∈ U, ∃ H ∈ U, recognized U w o p M X z T I H ∧ pointAt U w o M X z T I H y i

theorem seenTicket_code (w o u x t i : α) :
    Expressible (fun U v => seenTicket U (v w) (v o) (v u) (v x) (v t) (v i)) := by
  unfold seenTicket
  apply Expressible.bounded
  apply Expressible.conj (column_code _ _ _)
  apply Expressible.conj (allowed_code _ _ _ _)
  iterate 3
    apply Expressible.bounded
    apply Expressible.conj (column_code _ _ _)
  iterate 3 apply Expressible.bound
  exact (recognized_code _ _ _ _ _ _ _ _ _).conj (pointAt_code _ _ _ _ _ _ _ _ _ _)

theorem Window.ticket_iff (d : Window D U) (l : canonicalLevels U omegaZ ∅ (Cantor D))
    (b : x ∈ Cantor D) (a : T ∈ U) :
    seenTicket U omegaZ ∅ (Cantor D) x T i ↔ ticket D x T i := by
  have c : param D x ∈ Cantor D := col_mem d.model 2 b
  have r : param D (param D x) ∈ Cantor D := col_mem d.model 2 c
  unfold seenTicket
  simp only [d.col,d.allowed_iff,d.legal_iff d.model]
  constructor
  · rintro ⟨_,_,rfl,⟨φ,h⟩,_,_,rfl,_,_,rfl,_,_,rfl,M,f,I,_,H,_,j,k⟩
    rw [h] at j
    have o := (d.recognized_iff f).mp j
    exact ⟨φ,h,_,d.old f,_,_,o,(d.point_iff o f r).mp k⟩
  rintro ⟨φ,h,M,_,I,H,o,k⟩
  have f := d.contains l o a
  refine ⟨_,col_mem d.model 1 b,rfl,⟨φ,h⟩,_,c,rfl,_,col_mem d.model 1 c,rfl,
    _,r,rfl,_,f,_,d.trans _ f o.time,_,d.trans _ f o.book,?_,(d.point_iff o f r).mpr k⟩
  change recognized U _ _ (arg D x) _ _ _ _ _ _
  rw [h]
  exact (d.recognized_iff f).mpr o

theorem Window.ticket_member (d : Window D U) (b : x ∈ Cantor D) (a : T ∈ U)
    (h : ticket D x T i) : i ∈ U := by
  rcases mem_insert_iff.mp (h.bounds d.model b).2.2 with r|r
  · exact r.symm ▸ a
  exact d.trans _ a r

end
end VerificationMaster.Goldberg
