import Erdos1183.CleanWordPaid
import Erdos1183.GrowthChannels

/-!
A common scalar budget for the actual per-class estimates. An
additional prefix can be recorded by the two residues of its
additional period. The fully interpolated class pays no such cost.
-/
namespace Erdos1183.Near.Schedule
open Erdos1183.Word.Layout.Rows
noncomputable section

def tagPrice (i Q : ℕ) : ℕ := (Q+1)^32 * 2^((i+1)^8)
def extraTag (i Q inc : ℕ) : ℕ := tagPrice i Q * 2^(2*inc)
def bits (i : ℕ) := Growth.budget i / 64
def saving (i : ℕ) : ℝ := (Growth.budget i : ℝ)/(i:ℝ)^8

structure Thresholds (U : Erdos1183.Word.Layout) (a e i g M Q inc : ℕ) : Prop where
  large : 16 * (Growth.channels (group i)).batches ≤ Growth.budget i
  bits_pos : 0 < bits i
  room : (Growth.budget i:ℝ) ≤ 128*bits i
  tail : 2*saving i ≤ 3*bits i
  fresh : ∀ n : ℕ, 2^i ≤ 2*n → n ≤ 4*2^i →
    (extraTag i Q inc : ℝ) * freshOverhead U a e i g M n *
      (Growth.channels (group i)).anchorLoss n ≤ (2:ℝ)^(bits i)
  shortage : ∀ n : ℕ, 2^i ≤ 2*n → n ≤ 4*2^i →
    ((tagPrice i Q * freshOverhead U a e i g M n *
      (Growth.channels (group i)).coarseLoss : ℕ) : ℝ) * 2^(bits i+1) ≤
      Real.exp (coarseLoss (Growth.budget i) i - saving i)
  coarse : ∀ n : ℕ, 2^i ≤ 2*n → n ≤ 4*2^i →
    ((extraTag i Q inc * repeatCost U a e i g M n *
      (Growth.channels (group i)).coarseLoss : ℕ) : ℝ) ≤
      Real.exp (coarseLoss (Growth.budget i) i - saving i)
  fine : ∀ n l : ℕ, 2^i ≤ 2*n → n ≤ 4*2^i → group i ≤ l → l ≤ group i+1 →
    ((tagPrice i Q * fineCost U a e i g M n *
      (Growth.channels l).fiveLoss n : ℕ) : ℝ) ≤
      Real.exp (fineLoss (Growth.budget i) i - saving i)
  promoted : ∀ n : ℕ, 2^i ≤ 2*n → n ≤ 4*2^i →
    ((extraTag i Q inc * fineCost U a e i g M n *
      (Growth.channels (group i)).fiveLoss n : ℕ) : ℝ) * i^2 ≤
      Real.exp (extraLoss (Growth.budget i) i - saving i)

end
end Erdos1183.Near.Schedule
