import Erdos1183.TerminalConicForce
import Mathlib.Tactic.LinearCombination

/-! Three matches at one letter cannot be affinely aligned, even
when their digit increments are aligned only modulo the radix. -/

namespace Erdos1183.Terminal.Conic
open Angle Row Slot

variable {r s F J x y z B M L V t : ℤ} {P m : ℕ} {p : Fin m → ℕ} {b : Choice p}
variable {U : Channel M} {A B' : Pair}

theorem enlarge (h : NearZero b L x) (hl : L ≤ t) : NearZero b t x := by
  obtain ⟨v,hv,hb⟩ := h.witness
  exact ⟨v,hv,fun i => (hb i).trans hl⟩

theorem eliminate_mod (hg : Gaps M r s)
    (hm : (P:ℤ) ∣ r*z-(r+s)*y) (hp : 0 ≤ V)
    (hy : ShortMod P V (F*y^2+J*y)) (hz : ShortMod P V (F*z^2+J*z)) :
    ShortMod P (3*M^2*V) (s*(r+s)*(F*y^2)) := by
  have hh := hg.short (ShortMod.direct P (by rwa [abs_zero] : |(0:ℤ)| ≤ V)) hy hz
  have ht := (hh.mul ((abs_of_pos hg.left).le.trans hg.rl)).mono
    (show M*(3*M*V) ≤ 3*M^2*V by exact le_of_eq (by ring))
  apply ht.congr
  have he : r*Gaps.form r s 0 (F*y^2+J*y) (F*z^2+J*z) =
      s*(r+s)*(F*y^2) + (F*(r*z+(r+s)*y)+r*J)*(r*z-(r+s)*y) := by
    unfold Gaps.form; ring
  rw [he,Int.cast_add,Int.cast_mul _ (r*z-(r+s)*y),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hm,mul_zero,add_zero]

theorem linear_phase (U : Channel M) {A : Pair} (h : U.Agrees A) :
    ShortMod (radix U.p) U.B
      (phaseNum U.b*(A.g U.D)^2+(2*phaseNum U.b*(A.u/(U.D:ℤ)))*A.g U.D) := by
  rw [show phaseNum U.b*(A.g U.D)^2+(2*phaseNum U.b*(A.u/(U.D:ℤ)))*A.g U.D =
    phaseNum U.b*(A.v/(U.D:ℤ))^2-phaseNum U.b*(A.u/(U.D:ℤ))^2 by unfold Pair.g;ring]
  exact (fine U h).2

theorem straight (hg : Gaps M r s) (ha : U.Agrees A) (hb : U.Agrees B') (he : A.u = B'.u)
    (hm : (radix U.p:ℤ) ∣ r*B'.g U.D-(r+s)*A.g U.D) :
    (radix U.p:ℤ) ∣ A.g U.D := by
  have hh := linear_phase U hb
  rw [← he] at hh
  have hy := eliminate_mod hg hm U.control.bpos.le (linear_phase U ha) hh
  have hs : U.L ≤ 2*U.L := by have := U.control.lpos;omega
  have hm' := U.control.mpos
  have hz := U.expand
  have hp := U.control.bpos
  apply Angle.force U.control.toTame (enlarge (near U ha) hs) (mul_pos hg.right
    (add_pos hg.left hg.right)) ((mul_le_mul hg.sl hg.total
      (add_pos hg.left hg.right).le hg.pos.le).trans_eq (sq M).symm)
    U.control.nowrap U.control.sharp
  exact hy.mono (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity)) (by positivity))

end Erdos1183.Terminal.Conic
