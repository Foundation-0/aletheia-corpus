import Init

open Lean.Grind Std

namespace Probe

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem sq_nonneg (x : K) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hh := OrderedRing.mul_nonneg hn hn
    have e : (-x)*(-x) = x*x := by grind
    rw [← e]; exact hh

theorem sq_nonneg_pow (x : K) : 0 ≤ x^2 := by
  have e : x^2 = x*x := by grind
  rw [e]; exact sq_nonneg x

example (x : K) (h : 0 ≤ x) : 0 ≤ x^2 := by
  have := OrderedRing.mul_nonneg h h
  grind

example (x : K) (h : -1 ≤ x) (h2 : x ≤ 3) : 0 ≤ (x+1)*(3-x) := by
  have h1 : 0 ≤ x+1 := by grind
  have h3 : 0 ≤ 3-x := by grind
  exact OrderedRing.mul_nonneg h1 h3

example (x : K) : 0 ≤ (x+1)*(x-1)^2 := by
  by_cases h : 0 ≤ x+1
  · exact OrderedRing.mul_nonneg h (sq_nonneg_pow (x-1))
  · have hn : 0 ≤ -(x+1) := by grind
    have := OrderedRing.mul_nonneg hn (sq_nonneg_pow (x-1))
    have e : -(x+1)*(x-1)^2 = -((x+1)*(x-1)^2) := by grind
    grind

end Probe

namespace ProbeRat

def cat (j : Nat) : Rat := (Nat.choose (2*j) j : Rat) / ((j+1 : Nat) : Rat)

example : cat 3 = 5 := by decide
example : cat 4 = 14 := by decide
example (a : Rat) : (5/12 : Rat) + (1/20) + (8/15) = 1 := by decide
example : ((5:Rat)/12) * (-1) + ((1:Rat)/20) * (2) + ((8:Rat)/15) * 3 = 1 := by decide
example : (5:Rat)/12 * ((-1)^2) + (1/20) * ((2:Rat)^2) + (8/15) * (3^2) = 1 := by decide
example : ((3:Rat)/2)^2 = (9:Rat)/4 := by decide
example (a : Rat) : (a+1)^2 = a^2 + 2*a + 1 := by grind

end ProbeRat
