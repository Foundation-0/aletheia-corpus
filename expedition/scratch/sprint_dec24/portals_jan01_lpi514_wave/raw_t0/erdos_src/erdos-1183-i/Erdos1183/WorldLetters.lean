import Erdos1183.WorldAnchor

/-! Alignment of main and indexed readings by the original time. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Ticket Erdos1183.Row Word.Layout.Rows
variable {α : Type*} {A : Finset α} {F : α → Ticket} {e w h B Q : ℕ}

def mains (P : World) (F : α → Ticket) (i n : ℕ) (z : α) (j : Fin n) :=
  P.phase.main i ((F z).1.point j)

def fasts (P : World) (F : α → Ticket) (l n : ℕ) (z : α) (j : Fin n) :=
  P.phase.fastName l ((F z).1.point j)

theorem main_match {x y : α} {r s : Fin n}
    (he : P.mains F i n x r = P.mains F i n y s) :
    stream (P.book.V P.top (back i) i) (tick k) (P.center F k) (step F) x r =
    stream (P.book.V P.top (back i) i) (tick k) (P.center F k) (step F) y s := by
  rw [at_tick,at_tick]
  exact P.phase.main_eq.mp he

theorem fast_match {x y : α} {r : Fin n}
    (he : P.fasts F l n x r = P.fasts F l n y r) :
    stream (P.book.W P.top 0) (tick k) (P.center F k) (step F) x r =
      stream (P.book.W P.top 0) (tick k) (P.center F k) (step F) y r ∧
    (channels l).literal n (P.pair F x) r = (channels l).literal n (P.pair F y) r := by
  rw [at_tick,at_tick,pair,pair,Ticket.symbol,Ticket.symbol]
  exact P.phase.fast_eq.mp he

theorem align_time {β : Type*} {f : ℕ → β} (h : m = n) :
    Align (fun j : Fin m => f j.val) (fun j : Fin n => f j.val) := by
  subst n
  exact ⟨id,Function.injective_id,fun _ => rfl⟩

theorem main_align {x : α} (hi : (F x).1.i = i) (hn : (F x).1.n = n) :
    Align (fun j : Fin (F x).1.n => P.phase.main (F x).1.i ((F x).1.point j))
      (P.mains F i n x) := by
  rw [hi]
  exact align_time (f := fun j => P.phase.main i ((F x).1.point j)) hn

theorem fast_align {x : α} (hn : (F x).1.n = n) :
    Align (fun j : Fin (F x).1.n => P.phase.fastName l ((F x).1.point j))
      (P.fasts F l n x) :=
  align_time (f := fun j => P.phase.fastName l ((F x).1.point j)) hn

theorem inventory_pos (i Q : ℕ) : 0 < inventory i Q := lt_of_lt_of_le (by decide) (inventory_two i Q)
end World
end
end Erdos1183
