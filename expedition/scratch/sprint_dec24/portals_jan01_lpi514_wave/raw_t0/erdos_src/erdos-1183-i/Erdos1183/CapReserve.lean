import Erdos1183.CapVolume

/-! The last complete slot has sufficient volume for the assigned
fast period at the current band. No density assertion for a specific
residue is used here. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design
open Slot Word

theorem reserve_budget : ∀ᶠ i in atTop, budget i ≤ reserve (prior i) := by
  filter_upwards [prior_span,eventually_gt_atTop 0] with i h hi
  exact (budget_upper hi).trans (Nat.pow_le_pow_right (by decide)
    (show rank i+1 ≤ reserveLog (prior i) by unfold reserveLog;omega))

theorem reserve_period : ∀ᶠ i in atTop, (channels (group i)).period ∣ periodSize (prior i) := by
  filter_upwards [prior_span,eventually_gt_atTop 0] with i h hi
  exact divides (group_mono hi h.2.le)

namespace Kit
variable {H : ℕ} (v : Kit H)

theorem prior_on : ∀ᶠ i in atTop, On H (prior i) := by
  filter_upwards [prior_mark,prior_large.eventually (eventually_ge_atTop H)] with i h ht
  exact ⟨ht,h⟩

theorem volume_saving : ∀ᶠ i in atTop, ∀ u ≤ (channels (group i)).period,
    4*2^(v.book.dimensions (i+1))*u*2^budget i ≤ v.book.volume i := by
  filter_upwards [reserve_budget,reserve_period,prior_on (H := H),budget_strong 1 2,
    eventually_gt_atTop 0] with i hb hp ho hn hi
  intro u hu
  have w := v.large _ ho.1
  have hm := w.capacity
  have hr := reserve_pos (prior i)
  rw [one_mul] at hn
  have he := (v.total_dim (i+1)).trans hn
  have hc := w.paid.sub (hu.trans (Nat.le_of_dvd (valid _).positive hp))
  have ht := (((Bits.refl 2).mul (Bits.refl (v.book.dimensions (i+1)))).mul hc).mul
    (Bits.refl (budget i))
  exact (ht.mono (by omega : 2+v.book.dimensions (i+1)+reserve (prior i)/2+budget i ≤
    grain (prior i)*dimension (prior i))).le.trans (v.vol ho (prior_lt hi))
end Kit
end Design
end
end Erdos1183.Growth
