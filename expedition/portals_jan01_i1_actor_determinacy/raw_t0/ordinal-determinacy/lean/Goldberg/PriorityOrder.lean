import Goldberg.Labels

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

theorem record_earlier (m : ModelsZF D) (dc : DC D) (ad : AD D) (t : Theta D K)
    (h : recordAt D (firstSup D K) x p) (q : recordAt D (firstSup D K) y r) :
    precedes D x y ↔ Later r p := by
  rcases h with ⟨T,i,h,rfl⟩|⟨h,rfl⟩ <;> rcases q with ⟨S,j,q,rfl⟩|⟨q,rfl⟩ <;>
    simp only [Later,left_pair,right_pair]
  · exact h.earlier q
  · exact ⟨fun _ => .inl (h.below m dc ad t),fun _ => h.later q⟩
  · have s := q.below m dc ad t
    have o := firstSup_ord m dc ad t
    exact ⟨fun ⟨_,_,e,_⟩ => (h _ _ e).elim,fun a =>
      (mem_irrefl _ (a.elim (fun b => o.mem_trans b s) (fun b => b.1.symm ▸ s))).elim⟩
  exact ⟨fun ⟨_,_,e,_⟩ => (h _ _ e).elim,fun a =>
    (a.elim (mem_irrefl _) (fun b => notMem_empty _ b.2)).elim⟩

theorem ticket_order (m : ModelsZF D) (dc : DC D) (ad : AD D) (t : Theta D K) :
    Order D (Cantor D) (ticketEdges D) := by
  have k := firstSup_old m t.1
  let B := insert (firstSup D K) (firstSup D K)
  have q := lex_ordered m (m.adjoin k k) (next_ordinal (firstSup_ord m dc ad t))
  let P := fun x a => ∃ p ∈ prod B B, recordAt D (firstSup D K) x p ∧
    a = score D (prod B B) (lexEdges B) p
  apply order_of_proper m (m.power _ m.omega_mem) (ticketEdges_mem m)
  apply proper_with_labels (P := P) q.ordinal
  · intro x b
    obtain ⟨_,a,h⟩ := record_exists m dc ad t b
    exact ⟨_,q.value a,_,a,h,rfl⟩
  rintro x i y j _ _ _ _ ⟨p,b,h,rfl⟩ ⟨r,c,u,rfl⟩
  exact (ticketEdge_iff m i j).trans ((record_earlier m dc ad t u h).trans
    ((lex_step b c).symm.trans (q.exact_lt b c).symm))

end
end VerificationMaster.Goldberg
