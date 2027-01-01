import Erdos1183.TerminalRegime
import Erdos1183.CleanRowGain

/-! Uniform sublinear reserves in the binary logarithm. -/

namespace Erdos1183.World
open Finset Filter Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open Terminal Terminal.Run Recipe.Tuning
open scoped Classical
noncomputable section

variable {B H τ D C n i : ℕ} {F : Profile B} {A : Tree.Compare.Clock.Setup F}

theorem trial_price (a : ℕ) :
    ∀ᶠ i in atTop, 1024*(Layout.trialCost (cost (i+2)) (i+2)+1)*a ≤ 2^i := by
  filter_upwards [Layout.trialCost_small (by decide : 0 < 2),
    eventually_ge_atTop (2*(2048*a))] with i h hi
  have hb := h _ (Layout.index_cost (i+2))
  have hq : 0 < 2^(i/2) := by positivity
  have hu : 2048*a ≤ 2^(i/2) := (by omega : 2048*a ≤ i/2).trans (Nat.lt_two_pow_self).le
  calc
    _ ≤ 1024*(2*2^(i/2))*a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 2048*a*2^(i/2) := by ring
    _ ≤ 2^(i/2)*2^(i/2) := Nat.mul_le_mul_right _ hu
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem slow_price (a : ℕ) :
    ∀ᶠ i in atTop, 1024*(spend i+1)*a ≤ 2^i := by
  filter_upwards [spend_low (2048*a) 1] with i h
  have hp : 0 < spend i := by unfold spend parameter;positivity
  rw [pow_one] at h
  refine le_trans ?_ h
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_left (1024*a) (by omega : spend i+1 ≤ 2*spend i)).trans_eq (by ring)

theorem index_price (i : ℕ) : 2*(i+1) ≤ cost (i+2) := by
  have hi := (rank_pair (i+2)).1
  have ht : i+1 ≤ 2^(lg (i+2)+1) := le_trans (Nat.le_succ _) (lg_hi (i+2)).le
  refine (Nat.mul_le_mul_left 2 ht).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by unfold costLog;omega)

theorem volume_price :
    ∀ᶠ i in atTop, 2*(i+1) ≤ spend i ∧ 2*(i+1) ≤ 2^i := by
  filter_upwards [parameter_large 2 1,spend_low 1 1] with i h hu
  rw [pow_one] at h
  rw [pow_one,one_mul] at hu
  have hh : 2*(i+1) ≤ spend i := h.trans (Nat.le_self_pow (by decide) _)
  exact ⟨hh,hh.trans hu⟩

theorem price_scales (A : Tree.Compare.Clock.Setup F) :
    ∀ᶠ n in atTop, 1024*(rowTrial n+1) ≤ lead A n ∧ 1024*(wAt n+1) ≤ lead A n ∧
      Run.volume n ≤ 2^wAt n ∧ Run.volume n ≤ n ∧ Bits (Run.volume n) (rowBits n) ∧
      256 ≤ 2^wAt n ∧ back (idx n+2)+1 ≤ costLog (idx n+2) := by
  have hi : Tendsto idx atTop atTop := lg_large.comp lg_large
  obtain ⟨a,ha⟩ := eventually_atTop.mp Time.back_low
  filter_upwards [hi.eventually (trial_price (divisor A)),
    hi.eventually (slow_price (divisor A)),hi.eventually volume_price,
    hi.eventually (eventually_ge_atTop (a+8)),lg_large.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with n ht hs hv he hL hn
  have hh : 2^idx n ≤ lg n := lg_lo hL
  have hp : 0 < divisor A := Nat.succ_pos _
  have hw : 2*(idx n+1) ≤ wAt n := hv.1
  have hu := Run.volume.order n
  refine ⟨(Nat.le_div_iff_mul_le hp).mpr (ht.trans hh),(Nat.le_div_iff_mul_le hp).mpr (hs.trans hh),
    hu.trans (Nat.pow_le_pow_right (by decide) hw),
    hu.trans ((Nat.pow_le_pow_right (by decide) (hv.2.trans hh)).trans (lg_lo hn)),
    hu.trans (Nat.pow_le_pow_right (by decide) (index_price _)),
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 8 ≤ wAt n by omega),?_⟩
  have hc := ha (idx n+2) (by omega)
  unfold costLog
  omega

end
end Erdos1183.World
