import Erdos1183.SignedPhase
import Erdos1183.SquareLift

/-! A three-time quadratic difference is a positive integer multiple of
the quadratic phase of a pairwise displacement. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}


structure Gaps (M r s : ℤ) : Prop where
  left : 0 < r
  right : 0 < s
  total : r+s ≤ M

namespace Gaps

theorem pos (h : Gaps M r s) : 0 < M := (add_pos h.left h.right).trans_le h.total
theorem rl (h : Gaps M r s) : r ≤ M := (le_add_of_nonneg_right h.right.le).trans h.total
theorem sl (h : Gaps M r s) : s ≤ M := (le_add_of_nonneg_left h.left.le).trans h.total

def form (r s x y z : ℤ) := s*x-(r+s)*y+r*z

theorem bound (h : Gaps M r s) (hx : |x| ≤ V) (hy : |y| ≤ V) (hz : |z| ≤ V) :
    |form r s x y z| ≤ 3*M*V := by
  have hh (a b : ℤ) (ha : 0 < a) (hu : a ≤ M) (hb : |b| ≤ V) : |a*b| ≤ M*V := by
    rw [abs_mul,abs_of_pos ha]
    exact mul_le_mul hu hb (abs_nonneg _) h.pos.le
  unfold form
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
    (hh _ _ h.right h.sl hx) (hh _ _ (add_pos h.left h.right) h.total hy)))
    (hh _ _ h.left h.rl hz)).trans_eq (by ring))

theorem short (h : Gaps M r s) (hx : ShortMod P V x) (hy : ShortMod P V y) (hz : ShortMod P V z) :
    ShortMod P (3*M*V) (form r s x y z) := by
  have ha := hx.mul ((abs_of_pos h.right).le.trans h.sl)
  have hb := hy.mul ((abs_of_pos (add_pos h.left h.right)).le.trans h.total)
  have hc := hz.mul ((abs_of_pos h.left).le.trans h.rl)
  exact ((ha.sub hb).add hc).mono (by exact le_of_eq (by ring))

theorem eliminate (h : Gaps M r s) (he : form r s x y z = 0)
    (hx : ShortMod P V (F*x^2+J*x)) (hy : ShortMod P V (F*y^2+J*y))
    (hz : ShortMod P V (F*z^2+J*z)) :
    ShortMod P (3*M^2*V) (r*s*(F*(z-x)^2)) ∧
    ShortMod P (3*M^2*V) (s*(r+s)*(F*(y-x)^2)) := by
  have ha := h.short hx hy hz
  have h1 : (r+s)*form r s (F*x^2+J*x) (F*y^2+J*y) (F*z^2+J*z) =
      r*s*(F*(z-x)^2) + (F*(s*x+r*z+(r+s)*y) + (r+s)*J)*form r s x y z := by
    unfold form; ring
  have h2 : r*form r s (F*x^2+J*x) (F*y^2+J*y) (F*z^2+J*z) =
      s*(r+s)*(F*(y-x)^2) + (F*(r*z+(r+s)*y-s*x) + r*J)*form r s x y z := by
    unfold form; ring
  rw [he,mul_zero,add_zero] at h1 h2
  rw [← h1,← h2]
  exact ⟨(ha.mul ((abs_of_pos (add_pos h.left h.right)).le.trans h.total)).mono
    (le_of_eq (by ring)),(ha.mul ((abs_of_pos h.left).le.trans h.rl)).mono (le_of_eq (by ring))⟩

end Gaps
end
end Erdos1183.Angle
