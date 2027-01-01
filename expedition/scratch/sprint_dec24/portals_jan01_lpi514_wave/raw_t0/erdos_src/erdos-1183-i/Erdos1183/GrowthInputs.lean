import Erdos1183.GrowthBook
import Erdos1183.WordQuot

/-! Sufficient low-cutoff, exacted-height, and exposure bounds for
all five near-stage inequalities for the actual mixed-base word. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design
open Slot Word

structure Heights (a e i g M : ℕ) : Prop where
  earlier : a ≤ e
  low : a ≤ rank i/4
  exact : costLog e ≤ rank i/4
  step : i < g
  exposure : g ≤ envelope i
  time : Bits M (envelope i)

namespace Kit
variable {H M g Q : ℕ} (v : Kit H)

theorem sparse (i : ℕ) : (v.book.slot i).Sparse := by
  change (v.pane i).Sparse
  by_cases hi : On H i
  · rw [v.opened hi]
    let w := v.large i hi.1
    apply Pane.Fits.sparse
    exact w.cell_small.trans (Space.seed_ge.trans
      ((Nat.le_self_pow (by decide : 100 ≠ 0) _).trans w.datum.qlow))
  rw [v.shut hi]
  exact Pane.sparse_empty

theorem fees (h : Heights a e i g M) :
    FitsPrices v.book a e i g M (invoice H) := by
  refine ⟨h.step,h.exposure,h.time,⟨h.earlier,?_⟩,fun j _ => v.invoice_bits j,v.sound.total i⟩
  intro j hj
  refine ⟨?_,?_,(v.dimension_bound j).trans (hj.le.trans h.exposure)⟩
  · intro hh
    exact (v.raw j).2.trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (show j+1 ≤ rank i/4 from le_trans hh h.low)))
  · intro hh
    exact (v.radix_cost j).mono ((cost_mono hh.le).trans
      (Nat.pow_le_pow_right (by decide) h.exact))

theorem tests : ∀ᶠ i in atTop, ∀ {a e g M Q}, Heights a e i g M → ListRoom i Q →
    Thresholds v.book a e i g M Q (burst i) := by
  filter_upwards [thresholds] with i h
  exact fun ht => h (v.fees ht)
end Kit
end Design
end
end Erdos1183.Growth
