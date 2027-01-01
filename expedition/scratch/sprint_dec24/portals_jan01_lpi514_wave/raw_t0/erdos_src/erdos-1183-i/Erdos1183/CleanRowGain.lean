import Erdos1183.CleanRowLimits
import Erdos1183.CleanRowTrial

/-! Transfer a menu bill from the next band to its epoch.
The cubic height loss consumes only part of the eighth power. -/

namespace Erdos1183.Terminal.Run
open Finset Filter Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree.Compare.Clock Recipe.Tuning
open scoped Classical
noncomputable section

variable {D R n i j C a b c K s J t τ : ℕ}

theorem transfer_trial (hi : J ≤ i)
    (hb : budget (i+1) ≤ budget J * 2^(1+(i+1-J)/64)) :
    2^J * budget (i+1) ≤ 4*2^i*budget J := by
  calc
    _ ≤ 2^J * (budget J * 2^(1+(i+1-J)/64)) := Nat.mul_le_mul_left _ hb
    _ = 2^(J+(1+(i+1-J)/64))*budget J := by rw [pow_add]; ring
    _ ≤ 2^(2+i)*budget J :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [pow_add]; rfl

theorem gain_paid (hr : 0 < R) (hi : i ≤ 2*J) (hj : 3 ≤ J)
    (ht : 4096*R*t ≤ 256*budget (i+1)*(i+1)^3)
    (hb : 2^J * budget (i+1) ≤ 4*2^i*budget J) (hw : 2^i ≤ 2*R*s) :
    gainFits J s t := by
  have hy : i+1 ≤ J^2 := by
    rw [sq]
    exact (show i+1 ≤ 3*J by omega).trans (Nat.mul_le_mul_right _ hj)
  have hx : (i+1)^3 ≤ J^8 := by
    refine (Nat.pow_le_pow_left hy _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  unfold gainFits
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4096*R by positivity)
  calc
    _ = (2*2^J)*(4096*R*t) := by ring
    _ ≤ (2*2^J)*(256*budget (i+1)*(i+1)^3) := Nat.mul_le_mul_left _ ht
    _ = 512*(2^J*budget (i+1))*(i+1)^3 := by ring
    _ ≤ 512*(4*2^i*budget J)*J^8 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) hx
    _ = 2048*budget J*J^8*2^i := by ring
    _ ≤ 2048*budget J*J^8*(2*R*s) := Nat.mul_le_mul_left _ hw
    _ = _ := by ring

theorem row_gain (τ C R : ℕ) (hr : 0 < R) : ∀ᶠ n in atTop,
    gainFits (epoch τ (idx n-C)) (lg n/R) (rowTrial n+32*wAt n+32) := by
  filter_upwards [rounded hr,row_index.eventually (menu_room R),
    row_index.eventually (eventually_gt_atTop (τ+C)),lg_large.eventually (eventually_gt_atTop 0),
    (mixed_clock τ C).eventually Growth.late,
    (mixed_clock τ C).eventually (eventually_ge_atTop (2*C+20))]
    with n hm ht hi hp hd hj
  let J := epoch τ (idx n-C)
  have hJ : J ≤ idx n := (epoch_le (show τ < idx n-C by omega)).trans (Nat.sub_le _ _)
  have he : idx n-C < nextEpoch J := epoch_end _ _
  unfold nextEpoch at he
  change 2*C+20 ≤ J at hj
  have hb := transfer_trial hJ (hd (idx n+1) (hJ.trans (Nat.le_succ _)))
  exact gain_paid hr (by omega) (by omega) ht hb ((lg_lo hp).trans ((Nat.le_succ _).trans hm))

end
end Erdos1183.Terminal.Run
