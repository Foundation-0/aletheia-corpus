import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A lattice branch of a difference of squares. Every oriented
difference of two distinct lattice points occurs just once. -/

namespace Erdos1183.Terminal.Conic
open Finset
open scoped Classical

abbrev Point := ℤ × ℤ

variable {a b c d : ℤ} {x y z w : Point}

structure Arc (a b c d : ℤ) (x : Point) : Prop where
  scale : a ≠ 0
  lower : 0 ≤ a*x.2+c
  major : a*x.2+c < a*x.1+b
  level : (a*x.1+b)^2 - (a*x.2+c)^2 = d

namespace Arc

def majorSum (a b : ℤ) (x y : Point) := a*x.1+b+(a*y.1+b)
def minorSum (a c : ℤ) (x y : Point) := a*x.2+c+(a*y.2+c)

theorem slope (hx : Arc a b c d x) (hy : Arc a b c d y) :
    (x.1-y.1) * majorSum a b x y = (x.2-y.2) * minorSum a c x y := by
  apply mul_left_cancel₀ hx.scale
  unfold majorSum minorSum
  linarith only [hx.level,hy.level]

theorem orientation (hx : Arc a b c d x) (hy : Arc a b c d y) (hl : y.2 ≤ x.2) :
    y.1 ≤ x.1 := by
  have he := hx.slope hy
  have hp : 0 < majorSum a b x y := by
    unfold majorSum
    linarith only [hx.lower,hx.major,hy.lower,hy.major]
  have hq : 0 ≤ minorSum a c x y := add_nonneg hx.lower hy.lower
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    ((mul_nonneg (sub_nonneg.mpr hl) hq).trans he.ge) hp)

theorem strict (hx : Arc a b c d x) (hy : Arc a b c d y) (hn : x ≠ y) :
    |x.1-y.1| < |x.2-y.2| := by
  have ht : x.2 ≠ y.2 := by
    intro he
    exact hn (Prod.ext (le_antisymm (hy.orientation hx he.le) (hx.orientation hy he.ge)) he)
  have hq : 0 ≤ minorSum a c x y := add_nonneg hx.lower hy.lower
  have hr : minorSum a c x y < majorSum a b x y := add_lt_add hx.major hy.major
  apply lt_of_mul_lt_mul_right _ (hq.trans hr.le)
  have he := congrArg abs (hx.slope hy)
  rw [abs_mul,abs_mul,abs_of_nonneg hq,abs_of_nonneg (hq.trans hr.le)] at he
  exact he.trans_lt (mul_lt_mul_of_pos_left hr (abs_pos.mpr (sub_ne_zero.mpr ht)))

theorem sidon (hx : Arc a b c d x) (hy : Arc a b c d y)
    (hz : Arc a b c d z) (hw : Arc a b c d w)
    (hn : x ≠ y) (h1 : x.1-y.1 = z.1-w.1) (h2 : x.2-y.2 = z.2-w.2) :
    x = z := by
  have hh := hz.slope hw
  rw [← h1,← h2] at hh
  have he : (x.1-y.1)*(x.1-z.1) = (x.2-y.2)*(x.2-z.2) := by
    apply mul_left_cancel₀ (show (2:ℤ)*a ≠ 0 from mul_ne_zero (by decide) hx.scale)
    have hp := hx.slope hy
    have h₁ : w.1 = z.1 - (x.1-y.1) := by omega
    have h₂ : w.2 = z.2 - (x.2-y.2) := by omega
    unfold majorSum minorSum at hh hp
    rw [h₁,h₂] at hh
    linarith only [hh,hp]
  by_contra h
  have hu : |(x.1-y.1)*(x.1-z.1)| < |(x.2-y.2)*(x.2-z.2)| := by
    rw [abs_mul,abs_mul]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hx.strict hy hn).le
      (hx.strict hz h) (abs_nonneg _) ((abs_nonneg _).trans_lt (hx.strict hy hn))
  exact hu.ne (congrArg abs he)

end Arc
end Erdos1183.Terminal.Conic
