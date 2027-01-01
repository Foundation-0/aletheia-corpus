import Erdos1183.GrowthInputs
import Erdos1183.WordModular

/-! A completed slot pays for the arithmetic period, the dimension
loss, and the full gap between the log step and the forbidden length. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design
open Slot Word
namespace Kit
variable {H : ℕ} (v : Kit H)

theorem place_unit (i j : ℕ) : (v.book.D i).Coprime (channels j).period := by
  induction i with
  | zero =>
    rw [v.book.first]
    exact Nat.coprime_one_left _
  | succ i ih =>
    rw [v.book.next]
    have ht : (v.book.R i).Coprime (channels j).period :=
      (Fast.chain.reserve batch j).2.2.pow_left _
    exact (ih.mul_left (v.coprime i j)).mul_left ht

theorem mixes (hi : On H i) : (v.book.slot i).Mixes (periodSize i) := by
  let w := v.large _ hi.1
  change (v.pane i).Mixes _
  rw [v.opened hi]
  exact (w.fits w.datum).mixes w.seed_big
    ((Nat.pow_le_pow_right (by decide) w.dim_small).trans Space.seed_ge)
    (w.cell_small.trans Space.seed_ge)

theorem full (hi : On H i) : (v.book.slot i).count = 2^(grain i * dimension i) := by
  change (v.pane i).count = _
  rw [v.opened hi,pow_mul]
  rfl

theorem total_dim (i : ℕ) : v.book.dimensions i ≤ i^2 := by
  unfold Layout.dimensions
  refine le_trans (sum_le_sum (g := fun _ => i) (fun j hj =>
    (v.dimension_bound j).trans (mem_range.mp hj).le)) ?_
  simp [sq]

theorem vol_positive (i : ℕ) : 0 < (v.book.slot i).count :=
  pow_pos (v.sparse i).pos _

theorem vol (hi : On H h) (hh : h < i) :
    2^(grain h * dimension h) ≤ v.book.volume i := by
  rw [← v.full hi]
  exact Finset.single_le_prod' (f := fun j => (v.book.slot j).count)
    (fun j _ => v.vol_positive j) (mem_range.mpr hh)
end Kit
end Design
end
end Erdos1183.Growth
