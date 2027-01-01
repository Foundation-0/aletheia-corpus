import Erdos1183.WordBridge
import Erdos1183.WordCenter
import Erdos1183.Menu

/-! Uniform rows on a padded time interval. The anchor may occur
anywhere, including the last observation. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

namespace Layout

variable {U : Layout} {a b c e i j k H : ℕ} {x y : ℤ}


variable {α β : Type*} {s r : Finset α} {X Y : α → ℤ} {M g : ℕ}

def line (f : ℤ → β) (M : ℕ) (X Y : ℤ) (j : ℕ) := f (posAt X Y (min j M))

def moment (M k : ℕ) (z : Fin (M+1)) := (z.val:ℤ)-k

def start (X Y : α → ℤ) (k : ℕ) (x : α) := posAt (X x) (Y x) k

theorem shift (X Y : α → ℤ) (M k : ℕ) (x : α) (z : Fin (M+1)) :
    start X Y k x + moment M k z * Y x = posAt (X x) (Y x) z.val := by
  unfold moment start posAt
  ring

theorem rebase (f : ℤ → β) (X Y : α → ℤ) (M k : ℕ)
    (x : α) (z : Fin (M+1)) :
    stream f (moment M k) (start X Y k) Y x z = line f M (X x) (Y x) z.val := by
  rw [stream,shift,line,min_eq_left (Nat.le_of_lt_succ z.isLt)]

theorem unbase {f : ℤ → β} {n : ℕ}
    (h : Few s (stream f (moment M k) (start X Y k) Y) n) :
    Few s (fun x => line f M (X x) (Y x)) n := by
  refine h.of_fibers ?_
  intro x _ y _ he
  funext j
  have hu := congrFun he ⟨min j M, Nat.lt_succ_of_le (min_le_right _ _)⟩
  simp only [rebase,line,min_assoc,min_self] at hu
  exact hu

structure Lines (U : Layout) (H a i g M : ℕ) (s : Finset α) (X Y : α → ℤ) : Prop where
  low : a ≤ i
  room : i < g
  top : g ≤ H
  pos : 0 < M
  band : ∀ x ∈ s, U.Band i (Y x)
  inside : ∀ x ∈ s, ∀ j ≤ M, U.Q g (posAt (X x) (Y x) j) = U.Q g (X x)
  regular : ∀ j, a ≤ j → j < g → U.P j ≠ 1 → (U.slot j).Valid M

namespace Lines

variable (h : U.Lines H a i g M s X Y)
include h

theorem restrict (hr : r ⊆ s) : U.Lines H a i g M r X Y :=
  ⟨h.low,h.room,h.top,h.pos,fun x hx => h.band x (hr hx),
    fun x hx => h.inside x (hr hx),h.regular⟩

theorem rows (hk : k ≤ M) (hf : Fixed s (fun x => U.W H e (start X Y k x))) :
    U.Rows H a e i g M s (moment M k) (start X Y k) Y := by
  refine ⟨h.low,h.room,h.top,h.pos,?_,fun x hx => ⟨(h.band _ hx).pos.le,(h.band _ hx).high⟩,
    ?_,hf,h.regular⟩
  · intro z
    have := z.isLt
    unfold moment
    rw [abs_le]
    omega
  · intro x hx z
    rw [shift,start,h.inside x hx _ (Nat.le_of_lt_succ z.isLt),h.inside x hx _ hk]

end Lines
end Layout
end
end Erdos1183.Word
