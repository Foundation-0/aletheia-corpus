import Erdos1183.PriceExtra
import Erdos1183.WordCounts

/-! Price a product of readings. Large bin charges only arise at
or below the step height, even on a very long exposure slab. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t x y : ℕ}

open Row Row.Chart Word Word.Layout.Rows
variable {M R w g z P : ℕ} {B : ℤ} {U : Layout}
variable {fees : ℕ → ℕ}

structure Cover (U : Layout) (a e g z : ℕ) : Prop where
  inside : a ≤ e
  each : ∀ j < g, Item U a e j z

variable (v : Window n M z) (u : Cover U a e g z)
include v u

theorem interpolated_cost (i : ℕ) :
    Bits (Word.Layout.Rows.budget U a e i g n M (fun j => jointCost U e j n M))
      (allowance z*g) := by
  unfold Word.Layout.Rows.budget
  have h : ∀ j ∈ range g, Bits (Word.Layout.Rows.rate U a e i n M
      (fun j => jointCost U e j n M) j) (allowance z) := by
    intro j hj
    have hu := u.each j (mem_range.mp hj)
    unfold Word.Layout.Rows.rate
    split
    · exact v.low_bits hu u.inside ‹_›
    split
    · exact v.high_bits hu
    · exact v.interpolate hu
  simpa only [card_range] using Bits.uniform h

theorem observed_cost (hi : i < g) (localCost : ℕ → ℕ)
    (h : ∀ j ≤ i, Item U a e j z → Bits (localCost j) (allowance z+3*fees j)) :
    Bits (Word.Layout.Rows.budget U a e i g n M localCost)
      (allowance z*g+3*∑ j ∈ range (i+1), fees j) := by
  let F := fun j => allowance z + 3*(if j ≤ i then fees j else 0)
  have hp : ∀ j ∈ range g,
      Bits (Word.Layout.Rows.rate U a e i n M localCost j) (F j) := by
    intro j hj
    have hu := u.each j (mem_range.mp hj)
    unfold Word.Layout.Rows.rate
    split
    · exact (v.low_bits hu u.inside ‹_›).mono (Nat.le_add_right _ _)
    split
    · exact (v.high_bits hu).mono (Nat.le_add_right _ _)
    · rename_i hk
      have hj := le_of_not_gt hk
      simpa only [F,if_pos hj] using h j hj hu
  have he : (range g).filter (fun j => j ≤ i) = range (i+1) := by
    ext j; simp; omega
  have ht := Bits.prod hp
  unfold F at ht
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_range,mul_comm g,← mul_sum,
    ← sum_filter,he] at ht
  exact ht
end
end Erdos1183.Growth
