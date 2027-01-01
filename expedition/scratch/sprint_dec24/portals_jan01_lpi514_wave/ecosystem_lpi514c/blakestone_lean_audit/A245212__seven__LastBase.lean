import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- For a fixed core with moments x and y, tail r x y d is the part
of its moment equation below its leading term, at final exponent d. -/
namespace KrizekLastBase

def tail (r x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => tail r x y d + ((d+1)*x + y) * r^d

theorem geometricUpper (r x y d : ℕ) (hy : 0 < y) :
    r * tail r x y d < tail r x y d + (d*x+y)*r^d := by
  induction d with
  | zero => simpa [tail] using hy
  | succ d ih =>
    have ht : (d*x+y)*r^d ≤ ((d+1)*x+y)*r^d :=
      Nat.mul_le_mul_right _ (by simp [Nat.add_mul])
    have h := lt_of_lt_of_le ih (Nat.add_le_add_left ht _)
    simp only [tail, pow_succ]
    nlinarith only [h]

/-- The final base lies in the single-integer interval
    T ≤ g*r < T+g, where T=(d+1)*x+y. -/
theorem uniqueCandidate (r x y d g : ℕ) (hr : 0 < r) (hy : 0 < y)
    (eqn : g * r^(d+1) = tail r x y (d+1)) :
    (d+1)*x+y ≤ g*r ∧ g*r < (d+1)*x+y+g := by
  constructor
  · have h : ((d+1)*x+y)*r^d ≤ (g*r)*r^d := by
      calc
        _ ≤ tail r x y (d+1) := by simp [tail]
        _ = (g*r)*r^d := by rw [←eqn, pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos hr)
  · have h := geometricUpper r x y (d+1) hy
    rw [←eqn] at h
    have hh : (g*r)*r^(d+1) < ((d+1)*x+y+g)*r^(d+1) := by
      calc
        _ = r*(g*r^(d+1)) := by ring
        _ < _ := h
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right hh

end KrizekLastBase
#print axioms KrizekLastBase.uniqueCandidate
