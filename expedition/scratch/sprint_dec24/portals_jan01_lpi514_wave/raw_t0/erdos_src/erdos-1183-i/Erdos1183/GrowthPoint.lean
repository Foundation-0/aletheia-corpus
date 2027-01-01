import Erdos1183.GrowthLate
import Erdos1183.GrowthDilate

/-! Integer crossings of the interpolated scale. The eventual
one-step bound ensures that no sufficiently late level is skipped. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}


theorem rank_adjacent : ∀ᶠ i in atTop, rank (i+1) ≤ rank i+1 := by
  filter_upwards [smooth,group_short] with i hs hh
  have ht := hs.short (Nat.le_succ i) (by omega)
  have hm := Nat.mul_lt_mul_of_pos_left (mass_size i).2 (by decide : 0 < (2:ℕ))
  rw [← pow_succ'] at hm
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (((mass_size (i+1)).1.trans ht).trans_lt hm))

theorem rank_hits (n : ℕ) : ∃ i, n ≤ rank i :=
  (rank_large.eventually (eventually_ge_atTop n)).exists

def point (n : ℕ) := Nat.find (rank_hits n)

theorem point_ge (n : ℕ) : n ≤ rank (point n) := Nat.find_spec (rank_hits n)
theorem point_le (h : n ≤ rank i) : point n ≤ i := Nat.find_min' _ h

theorem point_iff : i < point n ↔ rank i < n :=
  ⟨fun h => lt_of_not_ge fun hh => h.not_ge (point_le hh),
    fun h => lt_of_not_ge fun hh => h.not_ge ((point_ge _).trans (rank_mono hh))⟩

theorem point_mono : Monotone point :=
  fun _ _ h => point_le (h.trans (point_ge _))

theorem point_large : Tendsto point atTop atTop := by
  refine tendsto_atTop.2 fun i => ?_
  filter_upwards [eventually_gt_atTop (rank i)] with n h
  exact (point_iff.mpr h).le

theorem reached : ∀ᶠ n in atTop, rank (point n) = n := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 rank_adjacent
  filter_upwards [point_large.eventually (eventually_gt_atTop k)] with n h
  have hh := hk (point n-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hh
  have ht : rank (point n-1) < n := point_iff.mp (by omega)
  exact le_antisymm (by omega) (point_ge _)

def fund (i : ℕ) := point (rank i+128)

theorem fund_above (i : ℕ) : i < fund i := point_iff.mpr (by omega)

theorem fund_level : ∀ᶠ i in atTop, rank (fund i) = rank i+128 := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 reached
  filter_upwards [rank_large.eventually (eventually_ge_atTop k)] with i hi
  exact hk _ (by omega : k ≤ rank i+128)
end
end Erdos1183.Growth
