import Erdos1183.TerminalTail
import Erdos1183.TerminalOptional

/-! Closed bit cost for a low fixed-time slice. Choose k large
before fixing the maximal-element threshold, then let n grow. -/

namespace Erdos1183.Terminal

variable {w K p M T L B i D k n d C h t a Z : ℕ}

def sliceBits (w d L Z k n : ℕ) :=
  ((k+1)*d+w/2^k+1) + (4*(maskPotential d L k+(n-k)*maskLoss Z n) + (2*k+3)*d)

theorem span_bits (k : ℕ) : spanAt (2*k)+1 ≤ 2^(2*k+3) := by
  have hp : 0 < (2:ℕ)^(2*k) := Nat.pow_pos (by decide)
  rw [spanAt,Nat.pow_add,show 2^3 = 8 by decide]
  omega

theorem low_cost_bits (w d L Z : ℕ) (hk : k ≤ n) :
    lowCost w d (levelBound L Z) (2*k) (2*n) ≤ 2^sliceBits w d L Z k n := by
  have h1 := binom_bits w d k
  have h2 := dyadic_total_bits d L Z hk
  have h3 := Nat.pow_le_pow_left (span_bits k) d
  rw [← Nat.pow_mul] at h3
  unfold sliceBits
  rw [Nat.pow_add,Nat.pow_add 2 (4*_)]
  exact Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)

theorem slice_cost_bits (w d i D T L : ℕ) (hk : k ≤ n) :
    sliceCost w d i D T L (2*k) (2*n) ≤ 2^sliceBits w d L (gridLoss i D T) k n :=
  low_cost_bits _ _ _ _ hk

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {S : Finset ℕ}

theorem SliceScale.low_time_bits (hsc : SliceScale w K p M T L B i D (2*k) (2*n) d C h)
    (ht : ProductTests S p M T L) (hr : RectangleFree S K)
    (hw : ∀ x, 0 < wt x) (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S) (t : ℕ) :
    (Tree.lowTime (HighFamily wt h) t).card ≤ 2^sliceBits w d L (gridLoss i D T) k n :=
  (hsc.low_time ht hr hw hs t).trans (slice_cost_bits _ _ _ _ _ _
    (Nat.le_of_mul_le_mul_left hsc.levels (by decide)))

end Erdos1183.Terminal
