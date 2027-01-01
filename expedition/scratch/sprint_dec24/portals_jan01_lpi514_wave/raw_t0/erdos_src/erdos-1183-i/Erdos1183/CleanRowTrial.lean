import Erdos1183.TerminalRowLaw
import Erdos1183.TerminalMenuCost
import Erdos1183.TerminalAnchorPay

/-! The trial menu is quadratic in the height with one factor
of the slot bit cost. Keep that factor linear to compare with
the actual row budget. -/

namespace Erdos1183.Terminal.Run
open Finset Filter Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree.Compare.Clock Recipe.Tuning
open scoped Classical
noncomputable section

variable {D R n i j C a b c K s J t τ : ℕ}

theorem spend_cost (hi : 12 ≤ order i) : spend i ≤ cost (i+2) := by
  have h : powerIndex i * 64 ≤ rank i := by
    rw [powerIndex,show (64:ℕ) = 2^6 by decide,← pow_add]
    exact le_trans (Nat.pow_le_pow_right (by decide) (by omega : order i/2+6 ≤ order i))
      (rank_lower i)
  rw [spend,parameter,← pow_mul,cost]
  apply Nat.pow_le_pow_right (by decide)
  exact h.trans ((rank_mono (Nat.le_add_right _ 2)).trans
    (by unfold costLog; omega))

theorem trial_margin (hb : 0 < b) (hi : 4 ≤ i) (hw : t ≤ b) :
    Layout.trialCost b (i+2)+32*t+32 ≤ 256*b*(i+1)^2 := by
  have hx : i+2+3 ≤ 2*(i+1) := by omega
  have ht : b ≤ b*(i+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hl : b*(i+1) ≤ b*(i+1)^2 :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)
  have ha : Layout.aliasCost b (i+2) ≤ 8*b*(i+1) := by
    refine (Nat.mul_le_mul (show b+3 ≤ 4*b by omega) hx).trans_eq ?_
    ring
  have hc : Layout.choiceCost b (i+2) ≤ 38*b*(i+1)^2 := by
    have hs : 5*b+Layout.aliasCost b (i+2)+6 ≤ 19*b*(i+1) := by
      linarith only [ha,ht,hb]
    exact (Nat.mul_le_mul hs hx).trans_eq (by ring)
  unfold Layout.trialCost Layout.poolCost
  linarith only [ha,hc,ht,hl,hb,hw]

theorem mixed_menu (hi : 4 ≤ i) (ho : 12 ≤ order i)
    (hp : 4096*R*cost (i+2) ≤ budget (i+1)*(i+1)) :
    4096*R*(Layout.trialCost (cost (i+2)) (i+2)+32*spend i+32) ≤
      256*budget (i+1)*(i+1)^3 := by
  have h := trial_margin (Nat.pow_pos (by decide : 0 < (2:ℕ)) (n := costLog (i+2)))
    hi (spend_cost ho)
  calc
    _ ≤ 4096*R*(256*cost (i+2)*(i+1)^2) := Nat.mul_le_mul_left _ h
    _ = 256*(4096*R*cost (i+2))*(i+1)^2 := by ring
    _ ≤ 256*(budget (i+1)*(i+1))*(i+1)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
    _ = _ := by ring

theorem menu_room (R : ℕ) :
    ∀ᶠ i in atTop,
      4096*R*(Layout.trialCost (cost (i+2)) (i+2)+32*spend i+32) ≤
        256*budget (i+1)*(i+1)^3 := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (Anchor.cost_ratio (4096*R))
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 4,
    order_large.eventually (eventually_ge_atTop 12)] with i h hi ho
  exact mixed_menu hi ho (hm (i+1) (by omega))

end
end Erdos1183.Terminal.Run
