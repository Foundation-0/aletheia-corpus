/- Reading edition
Defines pointwise domination of Ackermann levels seven through ten and verifies each
condition for functions dominating the corresponding ninefold iterate.
-/

import P.SpecialPoints.A.AckermannIterationScaleCalculus

namespace PureShimuraBounds2.J
def DominatesAckSeven (F : Sc) : Prop := ∀ R, ack 7 R ≤ F R
theorem hMulLe19 : AtIteratedScale 7 0 DominatesAckSeven := fun _ _ l R => (ack_le_base_scale 7 R).trans (l R)
def DominatesAckEight (F : Sc) : Prop := ∀ R, ack 8 R ≤ F R
theorem hMulBound7 : AtIteratedScale 8 0 DominatesAckEight := fun _ _ l R => (ack_le_base_scale 8 R).trans (l R)
def DominatesAckNine (F : Sc) : Prop := ∀ R, ack 9 R ≤ F R
theorem base_nine_dominates_ack_nine : AtIteratedScale 9 0 DominatesAckNine := fun _ _ l R => (ack_le_base_scale 9 R).trans (l R)
def DominatesAckTen (F : Sc) : Prop := ∀ R, ack 10 R ≤ F R
theorem base_ten_dominates_ack_ten : AtIteratedScale 10 0 DominatesAckTen := fun _ _ l R => (ack_le_base_scale 10 R).trans (l R)
end PureShimuraBounds2.J
