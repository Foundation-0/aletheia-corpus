import Erdos1183.TerminalRecipe

/-! Numerical choices for all bands at a given node length.
A is the reciprocal flat threshold, B the AP cap ratio, C the
common order cutoff, and Q a common multiple through C.
They stay fixed while the slow allowances u,w vary. -/

namespace Erdos1183.Terminal.Run.Recipe
open Finset Giant
open scoped Classical
noncomputable section

structure Tuning where
  A : ℕ
  B : ℕ
  C : ℕ
  Q : ℕ
  base : ℕ
  threshold : 0 < A
  capRatio : 0 < B
  room : 8192*A*B ≤ C
  pos : 0 < Q
  period : ∀ b, 0 < b → b ≤ C → b ∣ Q

namespace Tuning
variable (R : Tuning)

def H := 2^(R.Q+2)
def V := 2*R.H*R.Q^2
def scale := 2^32 + R.A + R.B + R.C + R.Q + R.H + R.V + R.base

def atSize (n u w l : ℕ) : Recipe where
  N := n
  Q := R.Q
  b := Nat.log 2 n / R.A
  h := Nat.log 2 n / R.A / R.H
  f := Nat.log 2 n / R.A / 128
  p := u^7
  q := 2^(8*u)
  g := 64*u
  t := u^6
  cap := R.B*Nat.log 2 n
  base := R.base
  w := w
  gap := R.C
  lower := l

structure Large (n u w l : ℕ) : Prop where
  fixed : R.scale ≤ u
  log : Nat.log 2 (Nat.log 2 n)+1 ≤ u
  slow : u^64 ≤ w
  width : w^4 ≤ Nat.log 2 n
  early : 20*w ≤ l
  late : 2*l ≤ Nat.log 2 n

theorem height_pos : 0 < R.H := Nat.pow_pos (by decide)
theorem stride_pos : 0 < R.V :=
  Nat.mul_pos (Nat.mul_pos (by decide) R.height_pos) (Nat.pow_pos R.pos)

variable {R} {n u w l : ℕ}

namespace Large
variable (h : R.Large n u w l)
include h

theorem big : 2^32 ≤ u := by have := h.fixed; unfold scale at this; omega
theorem A : R.A ≤ u := by have := h.fixed; unfold scale at this; omega
theorem B : R.B ≤ u := by have := h.fixed; unfold scale at this; omega
theorem C : R.C ≤ u := by have := h.fixed; unfold scale at this; omega
theorem Q : R.Q ≤ u := by have := h.fixed; unfold scale at this; omega
theorem H : R.H ≤ u := by have := h.fixed; unfold scale at this; omega
theorem V : R.V ≤ u := by have := h.fixed; unfold scale at this; omega
theorem base : R.base ≤ u := by have := h.fixed; unfold scale at this; omega

theorem pos : 0 < u := lt_of_lt_of_le (by decide) h.big

theorem spread : u ≤ w :=
  (Nat.le_self_pow (by decide : (64:ℕ) ≠ 0) u).trans h.slow

theorem bits : 2^32 ≤ w := h.big.trans h.spread

theorem visible : Nat.log 2 n < 2^u :=
  (Nat.lt_pow_succ_log_self (by decide) _).trans_le (Nat.pow_le_pow_right (by decide) h.log)

theorem enough : w^3 ≤ (R.atSize n u w l).b := by
  apply (Nat.le_div_iff_mul_le R.threshold).mpr
  exact (Nat.mul_le_mul_left _ (h.A.trans h.spread)).trans
    (by rw [← pow_succ];exact h.width)

theorem npos : 0 < n := by
  by_contra! hn
  have hv := h.width
  rw [show n=0 by omega,Nat.log_zero_right] at hv
  exact (Nat.pow_pos (by have := h.bits;omega : 0 < w)).not_ge hv

end Large
end Tuning
end
end Erdos1183.Terminal.Run.Recipe
