import Erdos1183.CleanLidStep
import Erdos1183.CleanLidCarry

/-!
Any prescribed exponential window fits inside the protected
dyadic schedule by enlarging its single integer constant C.
The last protected epoch begins after both the initial remote
transition and the lower threshold for exceptional later masks.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Near.Remote Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {C A k i J : ℕ}

theorem dyadic_square (ha : 16 ≤ A) : (2*A)^2 ≤ 2^A := by
  induction A,ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ 2 a]
    nlinarith only [ih,ha,Nat.mul_le_mul_right a ha]

def lastTime (P : World) (C i : ℕ) := epoch P.B (2^(C*root i))

theorem limit_fits (h : Available P.B C) (hi : P.B < i) (hc : 0 < C) :
    horizon i ≤ 2^(C*root i) := by
  have ha : 16 ≤ root i := by have := P.large; have := root_high i; omega
  exact (h.near i hi).trans ((Nat.pow_le_pow_left (root_high i).le 2).trans
    ((dyadic_square ha).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_left _ hc))))

theorem lastTime_epoch (P : World) (C i : ℕ) :
    epoch P.B (lastTime P C i) = lastTime P C i := epoch_idem ..

theorem lastTime_high (h : Available P.B C) (hi : P.B < i) (hc : 0 < C) :
    lastTime P C i ≤ 2^(C*root i) :=
  epoch_le (hi.trans_le ((horizon_ge i).trans (limit_fits h hi hc)))

theorem lastTime_begins (h : Available P.B C) (hi : P.B < i) (hc : 0 < C) :
    begins P.B (root i) ≤ lastTime P C i :=
  (begins_epoch P.B (root i)).ge.trans (epoch_mono P.B
    ((h.calendar.begins_safe hi).trans (limit_fits h hi hc)))

theorem lastTime_low (P : World) (i : ℕ) (hc : 2*k+1 ≤ C) :
    2^(k*i) ≤ lastTime P C i := by
  have ha : 1 ≤ root i := Nat.pow_pos (by decide : 0 < (2:ℕ))
  have hl : k*i + 1 ≤ C*root i := by
    have hh := Nat.mul_le_mul_right (root i) hc
    have ht := Nat.mul_le_mul_left k (root_high i).le
    nlinarith only [ha,hh,ht]
  have hd := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hl
  rw [pow_succ] at hd
  have he : 2^(C*root i) < nextEpoch (lastTime P C i) := epoch_end ..
  have hu := next_small (P.large.trans (show P.B < lastTime P C i from epoch_gt ..).le)
  omega

theorem next_fixed (hj : epoch P.B J = J) : epoch P.B (nextEpoch J) = nextEpoch J := by
  have he : epoch P.B (nextEpoch (epoch P.B J)) = nextEpoch (epoch P.B J) :=
    epoch_first P.B (indexAt P.B J+1)
  rwa [hj] at he

end
end Erdos1183.World.Lid
