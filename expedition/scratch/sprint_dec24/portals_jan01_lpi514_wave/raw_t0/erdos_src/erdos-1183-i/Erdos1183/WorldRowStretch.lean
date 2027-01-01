import Erdos1183.TerminalRegime
import Erdos1183.PriceSize

/-! The fixed collar of test heights only costs a bounded change
in slot rank. The angular budget is negligible on all of them. -/
namespace Erdos1183.World
open Finset Filter Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open Terminal Terminal.Run Terminal.Run.Recipe.Tuning
open scoped Classical
noncomputable section

variable {B H τ D C n i k j : ℕ} {F : Profile B} {A : Setup F}


theorem rank_collar (C : ℕ) :
    ∀ᶠ j in atTop, ∀ i, j-C ≤ i → rank j ≤ rank i+C := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp rank_adjacent
  filter_upwards [eventually_ge_atTop (k+C)] with j hj
  intro i hi
  have h (v : ℕ) : rank (i+v) ≤ rank i+v := by
    induction v with
    | zero => simp
    | succ v ih =>
      exact (hk (i+v) (by omega)).trans (Nat.succ_le_succ ih)
  exact (rank_mono (show j ≤ i+C by omega)).trans (h C)

theorem power_slack : ∀ᶠ j in atTop, 256*powerIndex j ≤ rank j := by
  filter_upwards [order_large.eventually (eventually_ge_atTop 16)] with j hj
  refine le_trans ?_ (rank_lower j)
  change 2^8 * 2^(order j/2) ≤ _
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem spend_stretch (C : ℕ) :
    ∀ᶠ j in atTop, ∀ i, j-C ≤ i →
      64*spend j ≤ stretch i ∧ 64*spend j ≤ budget i/128 := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    ((rank_strong 128 1).and (budget_base.and (rank_large.eventually (eventually_ge_atTop C))))
  filter_upwards [eventually_ge_atTop (k+C),power_slack,rank_collar C] with j hj hp hr
  intro i hi
  obtain ⟨hs,hb,hc⟩ := hk i (by omega)
  rw [pow_one] at hs
  have hl := hr i hi
  have he : 16384*spend j ≤ stretch i := by
    change 2^14 * (2^powerIndex j)^64 ≤ 2^scaleLog i
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold scaleLog;omega)
  have hu : stretch i ≤ 2*budget i :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show scaleLog i ≤ rank i by
      unfold scaleLog;omega)).trans hb
  constructor <;> omega

end
end Erdos1183.World
