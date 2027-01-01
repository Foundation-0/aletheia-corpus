import Erdos1183.GrowthPoint

/-! Put one slot at every sixty-fourth rank. Each sufficiently late
step has a completed slot before it that covers the current prefix. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}


def Mark (i : ℕ) := 64 ∣ rank i ∧ point (rank i) = i

def priorLevel (i : ℕ) := 64*(rank (i-1)/64)
def prior (i : ℕ) := point (priorLevel i)

theorem priorLevel_near : ∀ᶠ i in atTop, priorLevel i ≤ rank i ∧ rank i ≤ priorLevel i+64 := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 rank_adjacent
  filter_upwards [eventually_gt_atTop k] with i hi
  have h := hk (i-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h
  have := rank_mono (Nat.sub_le i 1)
  unfold priorLevel
  omega

theorem level_large : Tendsto priorLevel atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [rank_large.eventually (eventually_ge_atTop (n+64)),
    priorLevel_near] with i h hh
  omega

theorem prior_large : Tendsto prior atTop atTop := point_large.comp level_large

theorem prior_mark : ∀ᶠ i in atTop, Mark (prior i) := by
  filter_upwards [level_large.eventually reached] with i h
  unfold Mark prior
  rw [h]
  exact ⟨dvd_mul_right ..,rfl⟩

theorem prior_lt (hi : 0 < i) : prior i < i := by
  have hu : priorLevel i ≤ rank (i-1) := by unfold priorLevel; omega
  exact (point_le hu).trans_lt (by omega : i-1 < i)

theorem prior_span : ∀ᶠ i in atTop, rank i ≤ rank (prior i)+64 ∧ i < fund (prior i) := by
  filter_upwards [priorLevel_near] with i h
  have he : priorLevel i ≤ rank (prior i) := point_ge _
  exact ⟨by omega,point_iff.mpr (by omega)⟩

theorem Mark.gap (hi : Mark i) (hj : Mark j) (h : i < j) : rank i+64 ≤ rank j := by
  have ht := rank_mono h.le
  have hn : rank i ≠ rank j := by
    intro he
    exact h.ne (hi.2.symm.trans ((congrArg point he).trans hj.2))
  have := hi.1
  have := hj.1
  omega

theorem fund_near (c : ℕ) (hc : 0 < c) : ∀ᶠ i in atTop, (fund i-i)*c < i := by
  filter_upwards [rank_dilate c 129 0,fund_level] with i h ht
  by_contra! he
  have := h _ he
  simp only [pow_zero,mul_one] at this
  omega
end
end Erdos1183.Growth
