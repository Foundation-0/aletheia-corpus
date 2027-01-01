import Erdos1183.WorldBatch

/-! A class of anchored rows. The same class geometry is used for
a shortage, a promotion and a count at the record boundary. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Ticket Erdos1183.Row Word.Layout.Rows
variable {α : Type*} {A : Finset α} {F : α → Ticket} {e w h B Q : ℕ}

def center (P : World) (F : α → Ticket) (k : ℕ) (z : α) :=
  (F z).1.place P k
def step (F : α → Ticket) (z : α) := Y (F z)
def pair (P : World) (F : α → Ticket) (z : α) := address P (F z)
def tick (k : ℕ) (j : Fin n) : ℤ := (j.val:ℤ)-k

theorem tick_inj (k n : ℕ) : Function.Injective (tick (n := n) k) := by
  intro j m he
  unfold tick at he
  exact Fin.ext (by omega)

theorem at_tick {β : Type*} (f : ℤ → β) (P : World) (F : α → Ticket) (z : α)
    (k : ℕ) (j : Fin n) :
    stream f (tick k) (P.center F k) (step F) z j = f ((F z).1.place P j) := by
  rw [stream,center,step,Y,Ray.at_eq,Ray.at_eq,tick,Layout.posAt,Layout.posAt]
  congr 1
  ring

structure Slice (P : World) (S : Finset ℕ) (F : α → Ticket) (A : Finset α)
    (i e n w k h : ℕ) : Prop where
  some : A.Nonempty
  full : ∀ z ∈ A, (F z).1.Full P S
  height : ∀ z ∈ A, (F z).1.i = i
  size : ∀ z ∈ A, (F z).1.n = n
  tier : ∀ z ∈ A, (F z).1.tier P = w
  within : k < n
  anchored : Fixed A (fun z => P.book.W P.top e (P.center F k z))
  unique : ∀ z ∈ A, ∀ y ∈ A, (∀ j < n,
    P.Sight e h ((F z).1.point j) ((F y).1.point j)) → z = y

namespace Slice
variable (v : Slice P S F A i e n w k h)
include v

theorem prepared : P.kit.Prepared i := by
  obtain ⟨z,hz⟩ := v.some
  exact (v.height _ hz) ▸ (v.full z hz).toFits.prepared

theorem top : border i ≤ P.top := by
  obtain ⟨z,hz⟩ := v.some
  exact (v.height _ hz) ▸ (v.full z hz).top

theorem length : 2^i ≤ 2*n ∧ n ≤ 4*2^i := by
  obtain ⟨z,hz⟩ := v.some
  rw [← v.height _ hz,← v.size _ hz]
  exact (v.full z hz).sizes

theorem bound : n ≤ pad i := v.length.2

theorem band {z : α} (hz : z ∈ A) : P.book.Band i (step F z) := by
  rw [← v.height _ hz]
  exact (v.full z hz).band

theorem scaleBand {z : α} (hz : z ∈ A) : P.book.ScaleBand i (F z).1.d w := by
  rw [← v.height _ hz,← v.tier _ hz]
  exact Layout.tier_spec (v.full z hz).band

theorem localize {z : α} (hz : z ∈ A) (hj : j ≤ n) :
    P.book.Q (border i) ((F z).1.place P j) = P.book.Q (border i) (X P (F z)) := by
  have ht := hj.trans v.bound
  rw [← v.height _ hz] at ht ⊢
  exact (v.full z hz).localize j ht
end Slice
end World
end
end Erdos1183
