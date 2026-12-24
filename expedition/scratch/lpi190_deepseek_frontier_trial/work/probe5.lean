import Init
open Lean.Grind Std

#check OrderedRing.mul_nonneg
#check OrderedRing.add_nonneg
#check OrderedRing.mul_pos
#check OrderedRing.le_refl
#check OrderedRing.neg_nonpos
#check Ring.add_nonneg
#check OrderedRing.mul_le_mul_of_nonneg_left
#check OrderedRing.mul_le_mul_of_nonneg_right
#check OrderedRing.le_trans
#check OrderedRing.add_le_add
#check OrderedRing.neg_le_neg
#check OrderedRing.sub_nonneg
#check OrderedRing.mul_zero
#check OrderedRing.pow_nonneg

namespace T
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem sqNonneg (x : K) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hh := OrderedRing.mul_nonneg hn hn
    have e : (-x)*(-x) = x*x := by grind
    rw [← e]; exact hh

theorem sqNonneg3 (x : K) : 0 ≤ x*x*x*x := by
  have h := sqNonneg x
  have h2 : 0 ≤ (x*x)*(x*x) := OrderedRing.mul_nonneg h h
  have e : (x*x)*(x*x) = x*x*x*x := by grind
  rw [e] at h2; exact h2

example (x : K) (h : 0 ≤ x) (h2 : 0 ≤ x) : 0 ≤ x + x := by
  have := OrderedRing.add_nonneg h h2; exact this

example (x : K) (h : -1 ≤ x) : 0 ≤ x+1 := by grind
example (x : K) (h : x ≤ 3) : 0 ≤ 3-x := by grind

end T

namespace RatLit
example : ((5:Rat)/12) + (1/20) + (8/15) = 1 := by grind
example (a : Rat) : a - a = 0 := by grind
example (a : Rat) : (a+1)*(a-1) = a^2 - 1 := by grind
example : ((5:Rat)/12) * (-1) + ((1:Rat)/15)*(1/2) = (-1)/4 := by grind
end RatLit

namespace BinomNat
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

def catNat (j : Nat) : Nat := choose (2*j) j / (j+1)

example : choose 6 3 = 20 := by decide
example : catNat 3 = 5 := by decide
example : catNat 4 = 14 := by decide
end BinomNat
