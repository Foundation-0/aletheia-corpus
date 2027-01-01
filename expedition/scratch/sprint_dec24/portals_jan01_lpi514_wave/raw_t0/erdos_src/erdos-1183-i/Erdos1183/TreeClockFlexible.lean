import Erdos1183.TreeClockMoment

/-! Any fixed backward shift of the local clock can be chosen
before rounding to an epoch. This supplies room for the cap test
even at the smallest step under consideration. -/

namespace Erdos1183.Tree.Compare.Clock.Setup
open Growth Filter
open scoped Classical

variable {B : ℕ} {F : Dyadic.Profile B}

theorem flexible (A : Setup F) (H τ C : ℕ) :
    ∀ᶠ n in atTop, ∀ i, idx n - C ≤ i → i ≤ idx n →
      A.Moment H n (Time.epoch τ i) := by
  have hu : Tendsto idx atTop atTop := lg_large.comp lg_large
  filter_upwards [A.scales H,hu.eventually (eventually_ge_atTop (τ+4*C+8))] with n h hn
  intro i hl hi
  refine ⟨h,?_,(Time.epoch_le (by omega : τ < i)).trans hi⟩
  have hh := Time.epoch_end τ i
  unfold Time.nextEpoch at hh
  omega

end Erdos1183.Tree.Compare.Clock.Setup

