import Descent.Section
import Descent.Sync

namespace VerificationMaster.Descent
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z : Z}
set_option maxHeartbeats 1700000

open Exclusion

/-- Rank exclusion is used only for equality of first coordinates.
The two mixtures are taken in the order U-then-N and V-then-N. -/
theorem product (h : Charts D K L N T) (r : Table D K L N R)
    (test : Binary D K L T R) (o : K.IsOrdinal) (w : omegaZ ⊆ K)
    (ua : TA.Square.UAAt D K) (u : IsMeasure D L U) (v : IsMeasure D L V)
    (d : NoLimit D K L N U) (e : NoLimit D K L N V) :
    ProductTest D L L U V := by
  have m := h.zf
  have k := dom h.base
  have x := mixed m u h.square h.list
  have y := mixed m v h.square h.list
  obtain ⟨Q,P,c⟩ := on_product m k (pairing m k o w) ua x y
  have a := h.synced o u v d e c
  have b := h.synced o v u e d (c.symm m x y)
  refine ⟨_,_,h.family r v c.row,h.family r u c.col,?_⟩
  intro E t
  have he := (mem_powers.mp t).1
  obtain ⟨B,hb,i,j⟩ := test _ t
  have law := c.flip m x y (E := fun z w => pair z w ∈ B) (by unfold Pred₂; model)
  have leftSide := h.transfer r u v c.row a (p := fun a b => pair a b ∈ E)
    (q := fun z w => pair z w ∈ B) (by unfold Pred₂; model) (by unfold Pred₂; model) i
  have rightSide := h.transfer r v u c.col b (p := fun b a => pair a b ∈ E)
    (q := fun w z => pair z w ∈ B) (by unfold Pred₂; model) (by unfold Pred₂; model) j
  exact leftSide.trans (Iff.trans law rightSide.symm)

theorem square (h : Charts D K L N T) (r : Table D K L N R)
    (test : Binary D K L T R) (o : K.IsOrdinal) (w : omegaZ ⊆ K)
    (ua : TA.Square.UAAt D K) (u : IsMeasure D L U) (v : IsMeasure D L V)
    (d : NoLimit D K L N U) (e : NoLimit D K L N V) :
    Boundary.Square D L L U V :=
  square_of_test h.zf u v (product h r test o w ua u v d e)

end
end VerificationMaster.Descent
