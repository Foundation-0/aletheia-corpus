import Erdos1183.WorldTable
import Erdos1183.WorldClass

/-! Actual incidence certificates, including the active-tier
word in a fast class not realized in the current slab. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Ticket Erdos1183.Row Word.Layout.Rows
variable {α : Type*} {A : Finset α} {F : α → Ticket} {e w h B Q : ℕ}

theorem extras (P : World) (F : α → Ticket) (A : Finset α)
    (hb : Bits (extension (group i)).period (burst i)) :
    Few A (P.extra F (group i)) (inventory i Q * 2^(2*burst i)) := by
  obtain ⟨T,ht,h⟩ := upgrade_price (P := P) (A := A.image F) hb
  exact ⟨T,ht.trans (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide)
    (inventory_two i Q))),fun x hx => h _ (mem_image_of_mem F hx)⟩

namespace Slice
variable (v : Slice P S F A i e n w k h)
include v

theorem coarse (hl : h ≤ group i+1) (hb : Bits (extension (group i)).period (burst i)) :
    Encoded A P.book (channels (group i)) P.top (back i) e i (border i) (pad i)
      (inventory i Q * 2^(2*burst i)) (P.extra F (group i)) (tick (n := n) k)
      (P.center F k) (step F) (P.pair F) :=
  v.encoded (extras P F A hb) (v.upgraded hl)

theorem empty_rows (hm : m ≤ pad i) :
    P.book.Rows P.top (back i) e i (border i) (pad i) (∅ : Finset α)
      (tick (n := m) k) (P.center F k) (step F) := by
  refine ⟨v.prepared.back,border_gt v.prepared.pos,v.top,by unfold pad;positivity,
    ?_,by simp,by simp,by simp [Fixed],fun _ hj _ => v.prepared.regular hj⟩
  intro j
  have := v.within
  have := v.bound
  rw [tick,abs_le]
  omega

theorem fresh (hl : h ≤ group i+1) (hb : Bits (extension (group i)).period (burst i))
    (hf : Fixed A (fun z => (channels (group i)).symbol (P.fast + (F z).1.point k))) :
    Anchored A P.book (channels (group i)) P.top (back i) e i (border i) (pad i)
      w (inventory i Q*2^(2*burst i)) (P.extra F (group i)) (cap P.book i w)
      (fun _ => tick k) (P.center F k) (step F) (P.pair F) := by
  have sub (c) : (channels (group i)).inClass (P.pair F) A c ⊆ A := filter_subset .. 
  refine ⟨fun c => ⟨(v.all_lengths c).1,(v.all_lengths c).2.1⟩,
    v.fit,fun c => (extras P F A hb).restrict (sub c),?_,v.tier_step,?_,?_⟩
  · intro c D hd _
    rcases D.eq_empty_or_nonempty with rfl|⟨z,hz⟩
    · exact v.empty_rows (v.all_lengths c).2.1
    rw [← v.in_class (hd hz)]
    exact v.rows _ (hd.trans (sub c))
  · intro c
    rcases ((channels (group i)).inClass (P.pair F) A c).eq_empty_or_nonempty with
      he|⟨z,hz⟩
    · have h₁ := (v.all_lengths c).1
      have h₂ := Nat.pow_pos (n := i) (by decide : 0 < (2:ℕ))
      exact ⟨⟨0,by omega⟩,by rw [he];simp [Fixed]⟩
    rw [← v.in_class hz]
    refine ⟨⟨k,v.within⟩,?_⟩
    intro x hx y hy
    simp only [pair,Ticket.symbol]
    exact hf _ (sub _ hx) _ (sub _ hy)
  · intro c
    rcases ((channels (group i)).inClass (P.pair F) A c).eq_empty_or_nonempty with
      he|⟨z,hz⟩
    · rw [he];simp
    rw [← v.in_class hz]
    exact (v.upgraded hl).mono (sub _)
end Slice
end World
end
end Erdos1183
