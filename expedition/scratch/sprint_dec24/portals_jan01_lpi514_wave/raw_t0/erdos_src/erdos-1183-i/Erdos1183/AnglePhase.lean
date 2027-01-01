import Erdos1183.AngleLinear
import Erdos1183.AnglePair

/-! Measure all phase differences relative to the same primary origin X. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}

variable {m : ℕ} {p : Fin m → ℕ} {b : Choice p}
    {q L B C : ℤ}

open Gaps
variable {D R : ℕ} {a a' a'' : Pair}

variable {d X : ℤ}


def Pair.drift (a : Pair) (D P : ℕ) (F : ℤ) :=
  delta P (F*(a.v/(D:ℤ))) (F*(a.u/(D:ℤ)))

theorem Pair.drift_mod (a : Pair) (D P : ℕ) (F : ℤ) :
    (a.drift D P F : ZMod P) = (F : ZMod P)*a.g D := by
  rw [drift,delta_cast,g]
  push_cast
  ring

structure Reliable (b : Choice p) (D : ℕ) (L B M X d V : ℤ) (a : Pair) : Prop where
  hit : joint b L B (a.v/(D:ℤ)) = joint b L B (a.u/(D:ℤ))
  near : |a.u-X| ≤ M*d
  slow : (d+(D:ℤ))*|a.drift D (radix p) (phaseNum b)| ≤ (D:ℤ)*V

theorem Reliable.vector (h : Reliable b D L B M X d V a) (H : Tame b M q L B C) :
    NearZero b L (a.g D) := joint_near H.prime H.lpos h.hit

theorem floor_move (hd : 0 < D) (u x : ℤ) :
    (D:ℤ)*|u/(D:ℤ)-x/(D:ℤ)| ≤ |u-x|+D := by
  have hp : (0:ℤ) < D := by exact_mod_cast hd
  have hh := abs_sub (u-x) (Digits.below D u x)
  have ht := Digits.low_bound hd u x
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp]
  rw [show (D:ℤ)*(u/(D:ℤ)-x/(D:ℤ)) = u-x-Digits.below D u x by
    unfold Digits.below
    linarith only [Int.emod_add_mul_ediv u (D:ℤ),Int.emod_add_mul_ediv x (D:ℤ)]]
  exact hh.trans (add_le_add le_rfl ht)

theorem Reliable.phase (h : Reliable b D L B M X d V a) (H : Tame b M q L B C)
    (hd : 0 < D) :
    ShortMod (radix p) (B+2*M*V)
      (phaseNum b*(a.g D)^2+(2*phaseNum b*(X/(D:ℤ)))*(a.g D)) := by
  let z := a.drift D (radix p) (phaseNum b)
  have hm := H.mpos
  have hD : (0:ℤ) < D := by exact_mod_cast hd
  have ht : (D:ℤ)*|a.u/(D:ℤ)-X/(D:ℤ)| ≤ M*(d+(D:ℤ)) := by
    linarith only [floor_move hd a.u X,h.near,le_mul_of_one_le_left hD.le hm]
  have he : |2*(a.u/(D:ℤ)-X/(D:ℤ))*z| ≤ 2*M*V := by
    rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]
    apply le_of_mul_le_mul_left _ hD
    have hs : (d+(D:ℤ))*|z| ≤ (D:ℤ)*V := h.slow
    linarith only [mul_le_mul_of_nonneg_right ht (abs_nonneg z),
      mul_le_mul_of_nonneg_left hs (by omega : 0 ≤ M)]
  have hh := ShortMod.of_bin H.bpos (same_rough h.hit)
  apply (hh.sub (ShortMod.direct _ he)).congr
  have hu : (z : ZMod (radix p)) = (phaseNum b : ZMod (radix p))*a.g D := a.drift_mod _ _ _
  push_cast
  rw [hu]
  unfold Pair.g
  push_cast
  ring

end
end Erdos1183.Angle
