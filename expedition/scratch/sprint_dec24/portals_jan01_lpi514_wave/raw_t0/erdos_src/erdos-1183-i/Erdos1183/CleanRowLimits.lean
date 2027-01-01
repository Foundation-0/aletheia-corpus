import Erdos1183.TerminalRowLaw
import Erdos1183.GrowthLate

/-! The elementary clock and rounding estimates common to the
two terminal price margins. -/

namespace Erdos1183.Terminal.Run
open Finset Filter Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree.Compare.Clock Recipe.Tuning
open scoped Classical
noncomputable section

variable {D R n i j C a b c K s J t τ : ℕ}

theorem row_clock (τ : ℕ) : Tendsto (epoch τ) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (2*k)] with i hi
  have hv := epoch_end τ i
  unfold nextEpoch at hv
  omega

theorem row_index : Tendsto idx atTop atTop := lg_large.comp lg_large

theorem rounded (hr : 0 < R) :
    ∀ᶠ n in atTop, lg n+1 ≤ 2*R*(lg n/R) := by
  filter_upwards [lg_large.eventually (eventually_ge_atTop R)] with n hn
  have hp : 1 ≤ lg n/R := (Nat.le_div_iff_mul_le hr).mpr (by simpa using hn)
  calc
    _ ≤ R*(lg n/R+1) := Nat.lt_mul_div_succ _ hr
    _ ≤ R*(2*(lg n/R)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem seed_clock (τ : ℕ) :
    ∀ᶠ n in atTop, τ < powerIndex (idx n)/2 := by
  filter_upwards [row_index.eventually (power_order (2*(τ+1)) 0 2 (by decide))] with n h
  rw [pow_zero,mul_one] at h
  unfold powerIndex
  omega

theorem seed_rises (τ : ℕ) :
    Tendsto (fun n => seedEpoch τ (idx n)) atTop atTop := by
  apply (row_clock τ).comp
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [seed_clock k] with n h
  exact h.le

theorem mixed_clock (τ C : ℕ) :
    Tendsto (fun n => epoch τ (idx n-C)) atTop atTop := by
  apply (row_clock τ).comp
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [row_index.eventually (eventually_ge_atTop (k+C))] with n h
  omega

end
end Erdos1183.Terminal.Run
