import Exclusion.Order
import Exclusion.Length

namespace VerificationMaster.Exclusion
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r : Z}
set_option maxHeartbeats 1900000

/-- The small orders and unbounded ordinal powers force the exact
Ketonen order type, without a simultaneous selection of lower indices. -/
theorem exact_rank (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (t : Theta D T) (k : K ∈ T) (c : Initial D K) (s : SmallOrders D K)
    (tall : ∀ L ∈ T, ∃ N J B, OrdinalPower D K N J B ∧ L ∈ J)
    (total : ∀ P Q, IsMeasure D K P → IsMeasure D K Q →
      P = Q ∨ Ketonen D K P Q ∨ Ketonen D K Q P) :
    ∃ r ∈ D, TA.Index (measures D K) T r ∧
      (∀ j ∈ T, ∃ N ∈ measures D K, ev r N = j) ∧
      ∀ P Q, IsMeasure D K P → IsMeasure D K Q →
        (Ketonen D K P Q ↔ ev r P ∈ ev r Q) := by
  obtain ⟨I,hi,r,hr,i,onto,less⟩ :=
    index m dc (m.trans _ t.1 k) (t.2.1.mem k) total
  have e := length_exact m ad t k c s tall hi hr i onto less
  subst I
  exact ⟨_,hr,i,onto,less⟩

end
end VerificationMaster.Exclusion
