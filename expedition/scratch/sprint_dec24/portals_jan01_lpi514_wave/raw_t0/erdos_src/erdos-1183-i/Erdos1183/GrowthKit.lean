import Erdos1183.GrowthPane
import Erdos1183.GrowthPlaces

/-! A single infinite family of compatible panes. The starting
threshold is common to all subsequent uses. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design
open Slot Word

theorem order_le (i : ℕ) : order i ≤ rank i :=
  Nat.lt_two_pow_self.le.trans (rank_lower _)

theorem cost_log_small (c d : ℕ) : ∀ᶠ i in atTop, c*costLog i+d ≤ i := by
  filter_upwards [rank_weak (261*c+d) 1] with i h
  rw [pow_one] at h
  unfold costLog
  have hh := Nat.mul_le_mul_left c (order_le i)
  linarith only [h,hh,Nat.zero_le (c*rank i),Nat.zero_le (d*rank i),Nat.zero_le c]

theorem cost_small : ∀ᶠ i in atTop, cost i ≤ 2^i/4 := by
  filter_upwards [cost_log_small 1 2] with i h
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  rw [cost,show (4:ℕ) = 2^2 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

structure Kit (H : ℕ) : Prop where
  sound : Sound H
  large : ∀ i ≥ H, Space i
  small : ∀ i ≥ H, cost i ≤ 2^i/4

theorem kit : ∀ᶠ H in atTop, Kit H := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (space.and cost_small)
  filter_upwards [sound,eventually_ge_atTop k] with H hs h
  exact ⟨hs,fun _ hi => (hk _ (h.trans hi)).1,fun _ hi => (hk _ (h.trans hi)).2⟩

namespace Kit
variable {H : ℕ} (v : Kit H)

def pane (i : ℕ) : Pane :=
  if h : On H i then
    let w := v.large i h.1
    (w.fits w.datum).pane
  else Pane.empty

def book := layout v.pane

theorem opened (hi : On H i) :
    v.pane i = ((v.large i hi.1).fits (v.large i hi.1).datum).pane := by
  rw [pane,dite_eq_left hi]

theorem shut (hi : ¬On H i) : v.pane i = Pane.empty := by
  rw [pane,dite_eq_right hi]

theorem hidden_iff (i : ℕ) : v.book.P i ≠ 1 ↔ On H i := by
  change (v.pane i).P ≠ 1 ↔ _
  by_cases hi : On H i
  · rw [v.opened hi]
    exact ⟨fun _ => hi,fun _ => ((v.large i hi.1).large_radix _).ne'⟩
  rw [v.shut hi,Pane.empty_P]
  simp [hi]

theorem radix_cost (i : ℕ) : Bits (v.book.P i) (cost i) := by
  change Bits (v.pane i).P _
  by_cases hi : On H i
  · rw [v.opened hi]
    exact (v.large i hi.1).radix_bits _
  rw [v.shut hi,Pane.empty_P]
  exact Bits.one _

theorem dimension_bound (i : ℕ) : (v.book.slot i).m ≤ i := by
  change (v.pane i).m ≤ _
  by_cases hi : On H i
  · rw [v.opened hi]
    exact (v.large i hi.1).dim
  rw [v.shut hi]
  exact Nat.zero_le _

end Kit
end Design
end
end Erdos1183.Growth
