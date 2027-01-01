import Erdos1183.TreeClockFlexible

/-! A much earlier exact reading still resolves the angular frame
needed for all grids with logarithmic side lengths. -/

namespace Erdos1183.Tree.Compare.Clock
open Growth Growth.Design Filter Terminal.Run.Recipe.Tuning
open scoped Classical

def seedEpoch (τ i : ℕ) := Time.epoch τ (powerIndex i/2)
def seedExact (τ i : ℕ) := Time.exacted (seedEpoch τ i)
def gridReach (i : ℕ) := 2^(256*(i+10))

theorem seed_index (τ i : ℕ) : order i+1 ≤ 16*(lg (seedExact τ i)+1) := by
  have he : powerIndex i/2 < Time.nextEpoch (seedEpoch τ i) := Time.epoch_end _ _
  unfold Time.nextEpoch at he
  have h₀ : powerIndex i ≤ 4*seedEpoch τ i := by omega
  have hh : 2^(order i/2) ≤ 2^(2+(lg (seedEpoch τ i)+1)) := by
    rw [pow_add]
    exact h₀.trans (Nat.mul_le_mul_left _ (lg_hi _).le)
  have hl := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hh
  unfold seedExact Time.exacted lg
  rw [Nat.log_pow (by decide)]
  unfold lg at hl
  omega

theorem seed_large (τ : ℕ) : Tendsto (seedExact τ) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [order_large.eventually (eventually_ge_atTop (16*(k+1)))] with i hi
  have hl := seed_index τ i
  exact le_trans (by omega : k ≤ lg (seedExact τ i)) (Nat.log_le_self ..)

theorem seed_reach (τ : ℕ) :
    ∀ᶠ i in atTop, Reach (seedExact τ i) (gridReach i) := by
  filter_upwards [(seed_large τ).eventually (rank_strong (2^18) 4)] with i h
  have h₀ := Nat.pow_le_pow_left (seed_index τ i) 4
  rw [mul_pow] at h₀
  have h₁ := Time.log_cover i
  have h₂ := Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) (lg (seedExact τ i)+1)
  have hr : 19+(lg i+1) ≤ scaleLog (seedExact τ i) := by unfold scaleLog;omega
  refine (Bits.refl _).mono ((Nat.le_div_iff_mul_le (by decide : 0 < 128)).mpr ?_)
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hr)
  rw [pow_add]
  have := lg_hi i
  omega

end Erdos1183.Tree.Compare.Clock

