import Literature.Reduction

namespace VerificationMaster.Exclusion
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Literature
open Literature.Propagation

def NoLimit (D K L N U : Z) :=
  ∀ F, Family D L K F → (AE U fun a => Ketonen D K (ev F a) N) →
    (∀ A ∈ powers D K, A ∈ N ↔ AE U fun a => A ∈ ev F a) → False

end VerificationMaster.Exclusion
