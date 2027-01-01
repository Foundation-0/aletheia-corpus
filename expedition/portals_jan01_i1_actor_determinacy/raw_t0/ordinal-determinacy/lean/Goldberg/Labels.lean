import Goldberg.TicketRelation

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

theorem proper_with_labels {P : Z → Z → Prop} (o : A.IsOrdinal)
    (e : ∀ x ∈ I, ∃ a ∈ A, P x a)
    (r : ∀ x ∈ I, ∀ y ∈ I, ∀ a ∈ A, ∀ b ∈ A, P x a → P y b → (pair x y ∈ R ↔ b ∈ a)) :
    Proper D I R := by
  refine ⟨?_,?_,?_⟩
  · intro x i y j z k p q
    obtain ⟨a,h,u⟩ := e _ i
    obtain ⟨b,l,v⟩ := e _ j
    obtain ⟨c,g,w⟩ := e _ k
    exact (r _ i _ k _ h _ g u w).mpr ((o.mem h).mem_trans
      ((r _ j _ k _ l _ g v w).mp q) ((r _ i _ j _ h _ l u v).mp p))
  · intro x i y j z k p q s
    obtain ⟨a,h,u⟩ := e _ i
    obtain ⟨b,l,v⟩ := e _ j
    obtain ⟨c,g,w⟩ := e _ k
    have t := ((o.mem l).notMem_iff_subset (o.mem h)).mp
      (fun m => p ((r _ i _ j _ h _ l u v).mpr m))
    exact q ((r _ j _ k _ l _ g v w).mpr (t ((r _ i _ k _ h _ g u w).mp s)))
  intro B _ f
  obtain ⟨x,i,t⟩ := f
  obtain ⟨a,h,u⟩ := e _ i
  obtain ⟨_,⟨l,y,j,p,v⟩,b⟩ := ZFSet.mem_wf.has_min {z | z ∈ A ∧ ∃ x ∈ I, x ∈ B ∧ P x z}
    ⟨_,h,x,i,t,u⟩
  refine ⟨y,j,p,?_⟩
  intro z k s q
  obtain ⟨c,g,w⟩ := e _ k
  exact b _ ⟨g,_,k,s,w⟩ ((r _ j _ k _ l _ g v w).mp q)

def recordAt (D L x p : Z) :=
  (∃ T i, ticket D x T i ∧ p = pair T i) ∨ ((∀ T i, ¬ticket D x T i) ∧ p = pair L ∅)

theorem record_exists (m : ModelsZF D) (dc : DC D) (ad : AD D) (t : Theta D K) (b : x ∈ Cantor D) :
    ∃ p ∈ prod (insert (firstSup D K) (firstSup D K)) (insert (firstSup D K) (firstSup D K)),
      recordAt D (firstSup D K) x p := by
  let L := firstSup D K
  have h := next_ordinal (firstSup_ord m dc ad t)
  by_cases q : ∃ T i, ticket D x T i
  · obtain ⟨_,_,v⟩ := q
    have a := v.below m dc ad t
    have d := mem_insert_of_mem L a
    have r := (v.bounds m b).2.2
    have j := (mem_insert_iff.mp r).elim (fun e => e.symm ▸ d) (fun u => h.mem_trans u d)
    exact ⟨_,pair_mem_prod.mpr ⟨d,j⟩,.inl ⟨_,_,v,rfl⟩⟩
  have e := mem_insert L L
  exact ⟨_,pair_mem_prod.mpr ⟨e,void_type h ⟨_,e⟩⟩,
    .inr ⟨fun T i v => q ⟨T,i,v⟩,rfl⟩⟩

end
end VerificationMaster.Goldberg
