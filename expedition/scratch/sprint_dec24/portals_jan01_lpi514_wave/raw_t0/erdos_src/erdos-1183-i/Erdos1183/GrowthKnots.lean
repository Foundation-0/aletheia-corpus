import Erdos1183.GrowthBasics

/-! Interpolate the growth exponent on each interval of fourth powers.
The same expression holds at the right endpoint, despite rounding. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}


def span (k : ℕ) := (k+1)^4-k^4
def part (k n : ℕ) := 2^k + ((n-k^4)*2^k)/span k
def knot (n : ℕ) := part (quart n) n
def delta (n : ℕ) := 1 + (knot (n+1)-knot n)

theorem span_pos (k : ℕ) : 0 < span k :=
  Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self k) (by decide))

theorem span_add (k : ℕ) : span k + k^4 = (k+1)^4 :=
  Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem span_size (k : ℕ) : (k+1)^3 ≤ span k ∧ span k ≤ 4*(k+1)^3 := by
  have := span_add k
  constructor <;> linarith only [this,Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3)]

theorem part_left (k : ℕ) : part k (k^4) = 2^k := by simp [part]

theorem part_right (k : ℕ) : part k ((k+1)^4) = 2^(k+1) := by
  change 2^k + (span k*2^k)/span k = _
  rw [Nat.mul_div_cancel_left _ (span_pos k),
    pow_succ,mul_two]

theorem part_mono (k : ℕ) : Monotone (part k) := by
  intro n m hn
  exact Nat.add_le_add_left (Nat.div_le_div_right
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hn _))) _

theorem knot_part (hl : k^4 ≤ n) (hr : n ≤ (k+1)^4) : knot n = part k n := by
  rcases hr.eq_or_lt with h|h
  · subst n
    have hu : quart ((k+1)^4) = k+1 := by
      apply Nat.le_antisymm _ (root.mpr le_rfl)
      exact Nat.le_of_lt_succ (quart_lt.mpr (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)))
    rw [knot,hu,part_left,part_right]
  have hu : quart n = k := Nat.le_antisymm (Nat.le_of_lt_succ (quart_lt.mpr h)) (root.mpr hl)
  rw [knot,hu]

theorem next_knot (n : ℕ) : knot (n+1) = part (quart n) (n+1) :=
  knot_part ((quart_lo _).trans (Nat.le_succ _)) (quart_hi n)

theorem knot_mono : Monotone knot := by
  apply monotone_nat_of_le_succ
  intro n
  rw [next_knot]
  exact part_mono _ (Nat.le_succ _)

theorem knot_size (n : ℕ) : 2^quart n ≤ knot n ∧ knot n ≤ 2^(quart n+1) := by
  exact ⟨Nat.le_add_right _ _,
    ((part_mono (quart n)) (quart_hi n).le).trans_eq (part_right _)⟩

theorem delta_sum (n : ℕ) : n+knot n+delta n = n+1+knot (n+1) := by
  unfold delta
  have : knot n ≤ knot (n+1) := knot_mono (Nat.le_succ n)
  omega

end
end Erdos1183.Growth
