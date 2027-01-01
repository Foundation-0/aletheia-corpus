import Erdos1183.TreeCompass

/-! Transfer a single match by shifting the tested copy, or two
equal-motion matches by an integral linear combination. -/

namespace Erdos1183.Tree.Remote
open Finset Erdos1183.Angle Terminal.Giant Row Slot Erdos1183.Tree.Angle
open scoped Classical BigOperators

variable {M b c a u z : ℤ} {V : Channel M} {Y H n A : ℕ} {p q : Erdos1183.Angle.Pair}

theorem slide_budget {D : ℕ} {B v : ℤ} (hm : 1 ≤ Y)
    (hB : 0 ≤ B) (hv : ((n:ℤ)+D)*|v| ≤ (D:ℤ)*(Y*B))
    (hb : |b| ≤ (H:ℤ)) (hc : |b-c|+|c| ≤ 2*(H:ℤ)) :
    (|b-c|+|c|)*(3*D*B) + |b| *(2*|v|)*n ≤ 8*((H:ℤ)*Y*D*B) := by
  have hy : (1:ℤ) ≤ Y := by exact_mod_cast hm
  have he : (n:ℤ)*|v| ≤ (D:ℤ)*(Y*B) :=
    (mul_le_mul_of_nonneg_right (by omega : (n:ℤ) ≤ n + (D:ℤ)) (abs_nonneg _)).trans hv
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ 3*(D:ℤ)*B by positivity),
    mul_le_mul_of_nonneg_right hb (show 0 ≤ 2*|v| *n by positivity),
    mul_le_mul_of_nonneg_left he (Int.natCast_nonneg H),
    mul_le_mul_of_nonneg_right hy (show 0 ≤ (H:ℤ)*D*B by positivity)]

theorem Slow.slide (h : Slow V Y n p) (hm : 1 ≤ Y)
    (hq : Alias V q) (he : |p.offset-q.offset| + 2*(V.D:ℤ) < V.size)
    (hb : |b| ≤ (H:ℤ)) (hc : |b-c|+|c| ≤ 2*(H:ℤ))
    (hr : b*(u-p.u) = c*(q.u-p.u)) (hz : |z+a-u| ≤ n) :
    ((motion V p).test V.D 0 b a).Fits (period V) (8*width V Y H) z := by
  have hh := hq.strip
  rw [← h.toAlias.same hq he] at hh
  have hmove := h.toAlias.strip.transport hh hr
  have hs : |(((motion V p).key V.D 0).scale b).slope| = |b| *(2*|V.speed p|) := by
    change |b*(2*V.speed p)| = _
    rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]
  have hcost := slide_budget hm V.control.bpos.le h.step hb hc
  rw [← hs] at hcost
  have ht := hmove.move hz hcost
  rw [show (motion V p).test V.D 0 b a =
      (((motion V p).key V.D 0).scale b).shifted a by
    simp [Motion.test,Key.shifted,Key.scale,mul_add,mul_assoc]]
  exact ht.shifted

end Erdos1183.Tree.Remote



