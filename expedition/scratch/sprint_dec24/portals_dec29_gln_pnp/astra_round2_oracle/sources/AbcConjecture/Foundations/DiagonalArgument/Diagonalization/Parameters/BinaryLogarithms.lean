module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.Arithmetic

@[expose] public section

namespace AbcFoundations.Diagonal.Log

def Up (x n : ℕ) : Prop := x ≤ 2 ^ n
def Lo (x n : ℕ) : Prop := 2 ^ n ≤ x
def Is2 (x n : ℕ) : Prop := x = 2 ^ n

variable {x y n m : ℕ}

theorem Is2.up (h : Is2 x n) : Up x n := le_of_eq h
theorem Is2.lo (h : Is2 x n) : Lo x n := ge_of_eq h

theorem le_of (hx : Up x n) (hy : Lo y m) (h : n ≤ m) : x ≤ y :=
  (hx.trans (Nat.pow_le_pow_right two_pos h)).trans hy
theorem lt_of (hx : Up x n) (hy : Lo y m) (h : n < m) : x < y :=
  (Nat.lt_of_le_of_lt hx (Nat.pow_lt_pow_right one_lt_two h)).trans_le hy
theorem Up.mono (hx : Up x n) (h : n ≤ m) : Up x m := hx.trans (Nat.pow_le_pow_right two_pos h)
theorem Lo.mono (hx : Lo x n) (h : m ≤ n) : Lo x m := (Nat.pow_le_pow_right two_pos h).trans hx
theorem Up.of_le (hy : Up y n) (h : x ≤ y) : Up x n := h.trans hy
theorem Lo.of_le (hx : Lo x n) (h : x ≤ y) : Lo y n := hx.trans h

theorem Up.zero : Up 0 0 := Nat.zero_le _
theorem Up.one : Up 1 0 := le_rfl
theorem Up.two : Up 2 1 := le_rfl
theorem Up.lit (n : ℕ) : Up (OfNat.ofNat n) (OfNat.ofNat n) := Nat.lt_two_pow_self.le
theorem Up.two_pow (n : ℕ) : Up (2 ^ n) n := le_rfl
theorem Up.add (hx : Up x n) (hy : Up y m) : Up (x + y) (max n m + 1) := by
  have := hx.mono (le_max_left n m)
  have := hy.mono (le_max_right n m)
  unfold Up at *
  omega
theorem Up.mul (hx : Up x n) (hy : Up y m) : Up (x * y) (n + m) := (Nat.mul_le_mul hx hy).trans_eq (pow_add ..).symm
theorem Up.pow (hx : Up x n) (k : ℕ) : Up (x ^ k) (k * n) :=
  (Nat.pow_le_pow_left hx k).trans_eq (pow_mul' ..).symm
theorem Up.div (hx : Up x n) (hy : Lo y m) : Up (x / y) (n - m) := by
  refine Nat.div_le_of_le_mul (hx.trans ?_)
  calc 2 ^ n ≤ 2 ^ (m + (n - m)) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ y * 2 ^ (n - m) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hy
theorem Up.log_le (hx : Up x n) : Nat.log 2 x ≤ n := (Nat.log_mono_right hx).trans_eq (Nat.log_pow one_lt_two n)
theorem Up.lg (hx : Up x n) (hn : Up (n + 1) m) : Up (lg x) (3 * m) :=
  (hn.of_le (Nat.succ_le_succ hx.log_le)).pow 3

theorem Lo.of_pos (h : 1 ≤ x) : Lo x 0 := h
theorem Lo.pos (h : Lo x n) : 1 ≤ x := (Nat.two_pow_pos n).trans_le h
theorem Lo.two_pow (n : ℕ) : Lo (2 ^ n) n := le_rfl
theorem Lo.mul (hx : Lo x n) (hy : Lo y m) : Lo (x * y) (n + m) := (pow_add ..).trans_le (Nat.mul_le_mul hx hy)
theorem Lo.pow (hx : Lo x n) (k : ℕ) : Lo (x ^ k) (k * n) :=
  (pow_mul' ..).trans_le (Nat.pow_le_pow_left hx k)
theorem Lo.div (hx : Lo x n) (hy : Up y m) (h0 : 0 < y) (h : m ≤ n) : Lo (x / y) (n - m) := by
  refine (Nat.le_div_iff_mul_le h0).2 (le_trans ?_ hx)
  calc 2 ^ (n - m) * y ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ hy
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
theorem Lo.lg (x : ℕ) : Lo (lg x) 0 := Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem max_add (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by omega
theorem add_max (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by omega
theorem mul_max (a b c : ℕ) : c * max a b = max (c * a) (c * b) := (Nat.mul_max_mul_left ..).symm

macro "log_up" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply Is2.up; assumption) | exact Up.zero | exact Up.one | exact Up.two | exact Up.lit _
  | apply Up.add | apply Up.mul | exact Up.two_pow _ | apply Up.pow | (apply Up.div; on_goal 2 => assumption))
macro "log_lo" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply Is2.lo; assumption) | apply Lo.mul | exact Lo.two_pow _ | apply Lo.pow)

end AbcFoundations.Diagonal.Log
