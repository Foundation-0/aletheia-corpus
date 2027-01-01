import Erdos1183.WorldRowStart
import Erdos1183.WorldRowStretch

/-! The small loss of fair rank can be charged at any relevant height,
uniformly in the ambient word. -/
namespace Erdos1183.World
open Finset Filter Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open Terminal Terminal.Run Terminal.Run.Recipe.Tuning
open scoped Classical
noncomputable section

variable {B H τ D C n i k j : ℕ} {F : Profile B} {A : Setup F}


theorem thin_quotient (c : ℕ) :
    ∀ᶠ j in atTop, ∀ i ≤ j+3, c*stretch i ≤ 2^j := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (rank_weak 2 1)
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (2*c+3)] with j h hc
  have hj := hk (j+3) (by omega)
  rw [pow_one] at hj
  intro i hi
  have hr := rank_mono hi
  refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := c)).le).trans ?_
  rw [stretch,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold scaleLog;omega)

theorem row_mask (C : ℕ) (A : Setup F) :
    ∀ᶠ n in atTop, ∀ i, idx n-C ≤ i → i ≤ idx n+3 →
      Reach i (Run.volume n) ∧ 64*wAt n ≤ stretch i ∧ 64*wAt n ≤ budget i/128 ∧
        Kit.defect i ≤ lead A n/1024 := by
  have hi : Tendsto idx atTop atTop := lg_large.comp lg_large
  filter_upwards [row_room C,hi.eventually (spend_stretch C),
    hi.eventually (thin_quotient (128*1024*divisor A)),
    lg_large.eventually (eventually_gt_atTop 0)] with n hr hs ht hn
  intro i hl hu
  obtain ⟨hp,hb⟩ := hs i hl
  refine ⟨Bits.mono hr (by have := rel_stretch hl;omega),hp,hb,?_⟩
  refine (Nat.le_div_iff_mul_le (by decide : 0 < (1024:ℕ))).mpr ?_
  refine (Nat.le_div_iff_mul_le (show 0 < divisor A from Nat.succ_pos _)).mpr ?_
  unfold Kit.defect
  exact le_trans (le_of_eq (by ring)) ((ht i hu).trans (lg_lo hn))

end
end Erdos1183.World
