prelude
import Init
open Lean Grind
namespace Neighbor
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem square (x : R) : 0 ≤ x*x := by
  have h : 0 ≤ x ∨ x ≤ 0 := by grind
  cases h with
  | inl h => exact OrderedRing.mul_nonneg h h
  | inr h =>
    have h1 : 0 ≤ -x := by grind
    have h2 := OrderedRing.mul_nonneg h1 h1
    grind

/-- The three-target part of (B) after expanding the sum of pairwise
    squared differences. The signs are taken up to a common negation. -/
theorem three (a b c : R) (ha : 0 ≤ a) (hab : a ≤ b)
     (hbc : b ≤ c) (s : R)
     (hs : s = a+b-c ∨ s = a-b+c ∨ s = -a+b+c ∨ s = a+b+c) :
     90*s*s + 20*(c*c-a*a) ≥ 9*(a*a+b*b+c*c) := by
  have p1 := square (161*(a+b)-180*c)
  have p2 := square c
  have p3 := square (b-a)
  have p4 := OrderedRing.mul_le_mul_of_nonneg_left hab ha
  have p5 := OrderedRing.mul_le_mul_of_nonneg_left hbc ha
  have hb : 0 ≤ b := by grind
  have hac : a ≤ c := by grind
  have p6 := OrderedRing.mul_le_mul_of_nonneg_left hac hb
  have hc : 0 ≤ c := by grind
  have p7 := OrderedRing.mul_nonneg ha hc
  have p8 := OrderedRing.mul_nonneg hb hc
  rcases hs with h | h | h | h <;> subst s <;> grind
#print axioms three

/-- The two cleared scalar inequalities in the #98 proof are incompatible
    with 80 q ≤ 7 and 80 λ ≥ 13. Variables are scaled as in bound. -/
theorem scalar (l q h : R) (hl : 13 ≤ l) (hq : q ≤ 7) (hh : 0 ≤ h)
     (ha : 4*l*l - 8*l*q + 4*(l-q)*h + h*h ≤ 0)
     (hb : 396*l*l - 720*l*q + 236*l*h - 480*q*h - 101*h*h ≤ 0) : False := by
  have h13 : 0 ≤ l := by grind
  have h0 : 0 ≤ l - 13 := by grind
  have h1 := OrderedRing.mul_nonneg h0 h0
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left hq h13
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right hl hh
  have h4 := OrderedRing.mul_le_mul_of_nonneg_right hq hh
  have h5 := OrderedRing.mul_nonneg hh hh
  have h6 : 6*h ≤ 13 := by grind
  have h7 := OrderedRing.mul_le_mul_of_nonneg_right h6 hh
  grind
#print axioms scalar

/-- Scalar conclusion of the weighted argument in NEIGHBORS.md.
    q, l, h stand for 80 times q, λ, h respectively.
    w = 80 W / n², m = 80 E[t²], c = 80 Σ L / n² and v = 6400 V.
    The geometric premises are stated in denominator-cleared form.
    The conclusion is equivalent to k > 29 n / 80 - 1/3 over the reals. -/
theorem bound (n k q l h w m c v : R) (hn : 0 < n)
    (hcount : q*n = 80*(3*k - n + 1)) (hl : 20 ≤ l+q) (hh : 0 ≤ h)
    (hv : v ≤ q*h - h*h)
    (hm : 8*l*m ≤ 4*l*(l+h) + h*h)
    (hc : 4*l*c ≤ 4*l*h + 3*q*h + 5*h*h)
    (hw : 2*(l+h)-q ≤ w)
    (hw₁ : 2*l*w ≤ 6*l*m + v)
    (hw₂ : 90*l*w ≤ 261*l*m + 20*l*c + 45*v) :
    87*n < 240*k + 80 := by
  have hq : 7 < q := by
    apply Std.not_le.mp
    intro hq
    have hl₁ : 13 ≤ l := by grind
    have hl₂ : 0 ≤ l := by grind
    have hw₃ := OrderedRing.mul_le_mul_of_nonneg_left hw hl₂
    apply scalar l q h hl₁ hq hh <;> grind
  have h₀ := OrderedRing.mul_lt_mul_of_pos_right hq hn
  grind
#print axioms bound

end Neighbor
