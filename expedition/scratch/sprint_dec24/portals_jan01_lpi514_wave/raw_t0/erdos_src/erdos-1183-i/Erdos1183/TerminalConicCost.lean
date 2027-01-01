import Erdos1183.TerminalConicBins
import Mathlib.Tactic.Ring

/-! One numerical choice for a column count K+1 and a vertical
length s. The tests cap the full grid letter count at (K+1)s/32. -/

namespace Erdos1183.Terminal.Conic

variable {s W : ℕ}

def arcStep (W : ℕ) : ℕ := 1024*W^3

theorem arcStep_pos (hw : 0 < W) : 0 < arcStep W :=
  Nat.mul_pos (by decide) (Nat.pow_pos hw)

theorem packing (hw : 0 < W) (hs : 2^32*W^9 ≤ s) :
    32*(W^4*(4*budgetArc s (arcStep W))) ≤ W*s := by
  let k := arcStep W
  have hk : 1 ≤ k := arcStep_pos hw
  have hq : 1024*W^3*(4*s/k) ≤ 4*s := Nat.mul_div_le _ _
  have hd : 1+(2*k+1)^2 ≤ 10*k^2 := by
    have hr : 1 ≤ k^2 := Nat.pow_pos hk
    calc
      _ ≤ k^2 + (3*k)^2 := Nat.add_le_add hr (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  have he : 256*W^3*(1+(2*k+1)^2) ≤ s := by
    refine (Nat.mul_le_mul_left _ hd).trans (le_trans ?_ hs)
    rw [show k = 1024*W^3 from rfl]
    calc
      _ = (256*10*1024^2)*W^9 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have hb : 128*W^3*budgetArc s (arcStep W) ≤ s := by
    change 128*W^3*(4*s/k+1+(2*k+1)^2) ≤ s
    rw [add_assoc]
    rw [mul_add]
    rw [show 128*W^3*(4*s/k) = 128*(W^3*(4*s/k)) by ring,
      show 128*W^3*(1+(2*k+1)^2) = 128*(W^3*(1+(2*k+1)^2)) by ring]
    rw [mul_assoc] at hq he
    omega
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left W hb)

theorem enough_volume (hw : 0 < W) (hs : 2^32*W^9 ≤ s) :
    2*(W*s/32) + W^4*(4*budgetArc s (arcStep W)) < W*((s/2+2)/2) := by
  have ht : 0 < W*s := Nat.mul_pos hw
    (lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.pow_pos hw)) hs)
  have hp := packing hw hs
  have hh : W*s ≤ W*(4*((s/2+2)/2)) := Nat.mul_le_mul_left W (by omega)
  rw [mul_left_comm W 4] at hh
  omega

end Erdos1183.Terminal.Conic
