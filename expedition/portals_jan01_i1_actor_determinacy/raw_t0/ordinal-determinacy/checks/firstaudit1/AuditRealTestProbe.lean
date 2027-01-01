import RealTest.Result

namespace VerificationMaster.RealTest
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Search.Code.Listing Classical
variable {W D T X Y I J H K L F G A B C E M R U s i j k x y z d a b u r w v g : Z}
variable {test : Z → Z → Prop} {size : Z → Z}
set_option maxHeartbeats 1400000
example (lr : IsLR W D) (ad : AD D) (t : Theta D T)
    (a : X ∈ D) (b : Y ∈ D) (y : ImageOf D (Cantor D) Y)
    (p : Pred₂ D test) (s : Fn D size) (h : ∀ x ∈ X, size x ∈ T) :
    ∃ b ∈ T, ∀ K ∈ T, Initial D K → b ∈ K →
      ∀ x ∈ X, ∃ M, IsMeasure D K M ∧ ∃ F ∈ D,
        (AE M fun i => ev F i ∈ X ∧ size (ev F i) ∈ i) ∧
        (∀ y ∈ Y, AE M fun i => test (ev F i) y ↔ test x y) :=
  approximate_ad lr ad t a b y p s h

end
end VerificationMaster.RealTest
