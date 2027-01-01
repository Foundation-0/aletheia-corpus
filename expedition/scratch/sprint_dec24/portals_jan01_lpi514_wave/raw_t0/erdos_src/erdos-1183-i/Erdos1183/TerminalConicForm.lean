import Erdos1183.TerminalConicArc
import Mathlib.Tactic.LinearCombination

/-! An integer quadratic cannot identify two parallel copies of a
triple of distinct rows when the copies move by a common distance
along each vertical, in independently chosen directions. -/

namespace Erdos1183.Terminal.Conic

structure Form where
  A : ℤ
  B : ℤ
  C : ℤ
  D : ℤ
  E : ℤ

namespace Form
variable {Q R : Form} {x y z u v w h : ℤ}

def pure (Q : Form) (x t : ℤ) := Q.A*x^2 + Q.B*x*t + Q.C*t^2
def val (Q : Form) (x t : ℤ) := Q.pure x t + Q.D*x + Q.E*t
def dx (Q : Form) (x t : ℤ) := 2*Q.A*x+Q.B*t+Q.D
def dt (Q : Form) (x t : ℤ) := Q.B*x+2*Q.C*t+Q.E
def centered (Q : Form) (x t : ℤ) : Form := ⟨Q.A,Q.B,Q.C,Q.dx x t,Q.dt x t⟩

theorem sub (hq : Q.val x u = Q.val y v) :
    (Q.centered x u).val (y-x) (v-u) = 0 := by
  simp only [val,pure,centered,dx,dt] at *
  linear_combination -hq

theorem drift (Q : Form) (x u h : ℤ) :
    Q.val x (u+h) - Q.val x u = h*(Q.dt x u+Q.C*h) := by
  unfold val pure dt
  ring

theorem common (hq : Q.val x u = Q.val y v) (hr : Q.val x (u+h) = Q.val y (v+h))
    (hh : h ≠ 0) : Q.B*(y-x)+2*Q.C*(v-u) = 0 := by
  have h1 := Q.drift x u h
  have h2 := Q.drift y v h
  rw [hr,hq] at h1
  have := mul_left_cancel₀ hh (h1.symm.trans h2)
  unfold dt at this
  linear_combination -this

theorem opposite (hq : Q.val x u = Q.val y v) (hr : Q.val x (u+h) = Q.val y (v-h))
    (hh : h ≠ 0) : Q.B*(y-x)+2*Q.C*(v-u)+2*Q.dt x u = 0 := by
  have h1 := Q.drift x u h
  have h2 := Q.drift y v (-h)
  rw [hr,hq,sub_eq_add_neg v h] at h1
  rw [neg_mul,← mul_neg] at h2
  have := mul_left_cancel₀ hh (h1.symm.trans h2)
  unfold dt at this ⊢
  linear_combination this

theorem eliminate {a b c d : ℤ} (hc : c ≠ 0) (ht : c ≠ a)
    (hu : Q.val a b = 0) (hv : Q.val c d = 0)
    (hp : Q.B*a+2*Q.C*b = 0)
    (hs : a*d-b*c = 0 ∨ Q.B*c+2*Q.C*d+2*Q.E = 0) : Q.pure a b = 0 := by
  have hz : (a*d-b*c)*(a*Q.E+a*c*Q.B+a*d*Q.C+b*c*Q.C) = 0 := by
    rcases hs with hh | hh
    · rw [hh,zero_mul]
    · apply mul_eq_zero_of_right
      apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
      linear_combination a*hh + c*hp
  apply mul_left_cancel₀ (mul_ne_zero hc (sub_ne_zero.mpr ht))
  unfold val pure at hu hv
  unfold pure
  linear_combination a^2*hv - a*c*hu - hz

theorem two (hx : z ≠ x) (hy : z ≠ y) (hh : h ≠ 0)
    (hu : Q.val x u = Q.val y v) (hv : Q.val x u = Q.val z w)
    (hs : Q.val x (u+h) = Q.val y (v+h))
    (ht : Q.val x (u+h) = Q.val z (w-h) ∨
      (R.C ≠ 0 ∧ R.val x u = R.val y v ∧ R.val x u = R.val z w ∧
        R.val x (u+h) = R.val y (v+h) ∧ R.val x (u+h) = R.val z (w+h))) :
    Q.pure (y-x) (v-u) = 0 := by
  refine eliminate (Q := Q.centered x u) (sub_ne_zero.mpr hx) (by omega)
    (sub hu) (sub hv) (common (Q := Q) hu hs hh) ?_
  rcases ht with ht | ⟨hc,h1,h2,h3,h4⟩
  · exact Or.inr (opposite (Q := Q) hv ht hh)
  · left
    have h5 := common h1 h3 hh
    have h6 := common h2 h4 hh
    apply mul_left_cancel₀ (mul_ne_zero (show (2:ℤ) ≠ 0 by decide) hc)
    linear_combination (y-x)*h6 - (z-x)*h5

end Form
end Erdos1183.Terminal.Conic
