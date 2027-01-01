import Erdos1183.TerminalGiantTicket
import Erdos1183.TerminalConcentration

/-! A half-size box of bounded carry span, or two populous classes
with distant projected sums. The classes need no order relation
on the underlying ideals. -/

namespace Erdos1183.Terminal.Giant
open Finset
open scoped Classical
noncomputable section

variable {α : Type*} {S : Finset α} {f : α → ℕ} {M q P : ℕ}

def level (S : Finset α) (f : α → ℕ) (u : ℕ) :=
  S.filter fun x => f x = u

def Popular (S : Finset α) (f : α → ℕ) (P u : ℕ) :=
  S.card ≤ P * (level S f u).card

theorem unpopular_cost [DecidableEq α] (hm : (S.image f).card ≤ M) (hP : 2*q*M ≤ P) :
    2*q*(S \ S.filter (fun x => Popular S f P (f x))).card ≤ S.card := by
  classical
  let A := (S.image f).filter (fun u => ¬Popular S f P u)
  have hs : S \ S.filter (fun x => Popular S f P (f x)) ⊆ A.biUnion (level S f) := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ hx,
      fun hp => hn (mem_filter.mpr ⟨hx,hp⟩)⟩,mem_filter.mpr ⟨hx,rfl⟩⟩
  have h : P * (A.biUnion (level S f)).card ≤ M*S.card := calc
    _ ≤ P*(∑ u ∈ A, (level S f u).card) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ u ∈ A, P*(level S f u).card := mul_sum ..
    _ ≤ ∑ _u ∈ A, S.card := sum_le_sum fun u hu =>
      le_of_not_ge (mem_filter.mp hu).2
    _ ≤ M*S.card := by
      rw [sum_const,Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hm)
  rcases S.eq_empty_or_nonempty with hs' | hs'
  · simp [hs']
  have hpos := (card_pos.mpr (hs'.image f)).trans_le hm
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [← Nat.mul_assoc,Nat.mul_comm M]
  exact (Nat.mul_le_mul hP (card_le_card hs)).trans h

variable {β : Type*} [PartialOrder β] [Fintype β] [DecidableEq β]
variable {cw : β → ℕ} {D top : ℕ}

def Dominant (cw : β → ℕ) (top : ℕ) :=
  ∃ C U : Finset β, IsIdeal C ∧ IsIdeal U ∧ C ⊆ U ∧
    (∀ x ∈ U \ C, cw x ≤ top) ∧ (ideals β).card ≤ 2*(Tree.box C U).card

theorem populous {f : Finset β → ℕ} {E : ℕ}
    (ht : D+E ≤ top) (he : ∀ I, f I ≤ weight cw I ∧ weight cw I ≤ f I + E)
    (hq : Fintype.card β ≤ q)
    (hm : ((ideals β).image f).card ≤ M) (hP : 2*q*M ≤ P)
    (hn : ¬Dominant cw top) :
    ∃ u v, Popular (ideals β) f P u ∧ Popular (ideals β) f P v ∧ u+D < v := by
  by_contra! h
  let S := (ideals β).filter (fun I => Popular (ideals β) f P (f I))
  have hs : ∀ I ∈ S, ∀ J ∈ S, weight cw I ≤ weight cw J + top := by
    intro I hi J hj
    have h1 := h (f J) (f I) (mem_filter.mp hj).2 (mem_filter.mp hi).2
    have h2 := (he I).2
    have h3 := (he J).1
    omega
  obtain ⟨C,U,hC,hU,hw,-,-,hcnt⟩ := concentrated_box cw top S hs
  have hh := hcnt.trans (Nat.mul_le_mul_right _ hq)
  have h2 := Nat.mul_le_mul_left 2 hh
  rw [← Nat.mul_assoc] at h2
  have h3 := h2.trans (unpopular_cost hm hP)
  have hi := card_sdiff_add_card_inter (ideals β) (Tree.box C U)
  have hle : (ideals β ∩ Tree.box C U).card ≤ (Tree.box C U).card :=
    card_le_card inter_subset_right
  have hge : (ideals β).card ≤ 2*(Tree.box C U).card := by omega
  have hpos : 0 < (ideals β).card :=
    card_pos.mpr ⟨∅,mem_ideals.mpr (fun _ _ _ h => (notMem_empty _ h).elim)⟩
  obtain ⟨I,hI⟩ := card_pos.mp (show 0 < (Tree.box C U).card by omega)
  exact hn ⟨C,U,hC,hU,(Tree.mem_box.mp hI).2.1.trans (Tree.mem_box.mp hI).2.2,hw,hge⟩

end
end Erdos1183.Terminal.Giant
