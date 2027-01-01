import Goldberg.CanonicalLevels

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

def ticket (D x T i : Z) :=
  ∃ φ : Form (Fin 2), arg D x = natZ (serial φ Fin.val 2) ∧ ∃ M ∈ D, ∃ I H,
    Origin φ M (Cantor D) (arg D (param D x)) T I H ∧
    i = ev (scores D M (arg D (param D x)) T I H) (param D (param D x))

theorem ticket.unique (h : ticket D x T i) (r : ticket D x S j) : T = S ∧ i = j := by
  obtain ⟨φ,a,_,_,_,_,o,rfl⟩ := h
  obtain ⟨ψ,b,_,_,_,_,q,rfl⟩ := r
  obtain rfl := serial_injective φ ψ Fin.val Fin.val_injective (fun i => i.isLt)
    (natZ_inj.mp (a.symm.trans b))
  obtain ⟨rfl,rfl,rfl,rfl⟩ := o.identical q
  exact ⟨rfl,rfl⟩

theorem ticket.bounds (m : ModelsZF D) (b : x ∈ Cantor D) (h : ticket D x T i) :
    T ∈ D ∧ T.IsOrdinal ∧ i ∈ insert T T := by
  obtain ⟨_,_,_,a,_,_,o,rfl⟩ := h
  have f := (o.cover_scores m a).2.1
  rw [←o.index]
  exact ⟨m.trans _ a (o.display o.top),o.ord.mem o.top,value f (col_mem m 2 (col_mem m 2 b))⟩

theorem ticket.below (m : ModelsZF D) (dc : DC D) (ad : AD D) (t : Theta D K)
    (h : ticket D x T i) : T ∈ firstSup D K := by
  obtain ⟨_,_,_,a,_,_,o,_⟩ := h
  exact (firstSup_mem m dc ad t).mpr ⟨_,_,_,a,_,_,_,o,o.top⟩

theorem issue (m : ModelsZF D) (o : Origin φ M (Cantor D) z T I H) (a : M ∈ D)
    (b : i ∈ I) : ∃ x ∈ Cantor D, ticket D x T i := by
  obtain ⟨y,c,e⟩ := im_iff.mp ((o.cover_scores m a).2.2 b)
  have j : natZ (serial φ Fin.val 2) ∈ Cantor D :=
    mem_powers.mpr ⟨natZ_mem m _,(isOrdinal_toZFSet _).subset_of_mem (natZ_in_omega _)⟩
  obtain ⟨p,_,f,g⟩ := links m 0 o.input c
  obtain ⟨q,_,r,s⟩ := links m 0 j p
  refine ⟨_,q,φ,r,_,a,I,H,?_⟩
  unfold arg param
  rw [s,f,g]
  exact ⟨o,e.symm⟩

theorem all_tickets (m : ModelsZF D) (dc : DC D) (ad : AD D) (t : Theta D K)
    (a : i ∈ firstSup D K) :
    ∃ T, i ∈ insert T T ∧ ∀ j ∈ insert T T, ∃ x ∈ Cantor D, ticket D x T j := by
  obtain ⟨_,_,_,b,_,_,_,o,r⟩ := (firstSup_mem m dc ad t).mp a
  exact ⟨_,o.index ▸ r,fun _ h => issue m o b (o.index.symm ▸ h)⟩

end
end VerificationMaster.Goldberg
