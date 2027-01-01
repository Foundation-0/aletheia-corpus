import Erdos1183.GrowthBasics
import Erdos1183.Layout

/-! Rounding each place to the next power of two times the current
odd product gives exact divisibility and a large raw radix. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}



namespace Design
open Word

def fill (i D : ℕ) := 2^(2^(i+1)-lg D)
def place (A : ℕ → Pane) : ℕ → ℕ
  | 0 => 1
  | i+1 => let d := place A i * (A i).P
           d * fill i d

theorem place_pos (A : ℕ → Pane) (i : ℕ) : 0 < place A i := by
  induction i with
  | zero => exact Nat.one_pos
  | succ i ih =>
    rw [place]
    exact Nat.mul_pos (Nat.mul_pos ih (A i).ppos) (Nat.pow_pos (by decide))

def layout (A : ℕ → Pane) : Layout where
  slot := A
  D := place A
  R i := fill i (place A i * (A i).P)
  first := rfl
  pos := place_pos _
  raw_pos _ := Nat.pow_pos (by decide)
  next _ := rfl

theorem rounded (i : ℕ) (hd : 0 < d) :
    2^(2^(i+1)) ≤ d * fill i d := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (lg_lo hd))
  rw [fill,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem below (i : ℕ) (hd : lg d ≤ 2^(i+1)) :
    d * fill i d < 2^(2^(i+1)+1) := by
  have hh := Nat.mul_lt_mul_of_pos_right (lg_hi d) (show 0 < fill i d from Nat.pow_pos (by decide))
  rw [fill,← pow_add,show lg d+1+(2^(i+1)-lg d) = 2^(i+1)+1 by omega] at hh
  exact hh

theorem place_lower (A : ℕ → Pane) (hi : 0 < i) : 2^(2^i) ≤ (layout A).D i := by
  cases i with
  | zero => omega
  | succ i => exact rounded _ (Nat.mul_pos (place_pos A i) (A i).ppos)

theorem raw_le (A : ℕ → Pane) (i : ℕ) : (layout A).R i ≤ 2^(2^(i+1)) :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
end Design
end
end Erdos1183.Growth
