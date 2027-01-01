import SupportBase.Result
import Literature.Reduction

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000


open Literature.Propagation

theorem pair_below (lr : IsLR W D) (ad : AD D) (t : Theta D K)
    (below : ∀ i ∈ K, TA.Square.UAAt D i)
    {J V : Z} (a : I.IsOrdinal) (b : J.IsOrdinal)
    (u : IsMeasure D I U) (v : IsMeasure D J V) : ProductTest D I J U V :=
  Reduction.from_below lr.1.1 t a b u v (small lr ad a u) (small lr ad b v) below

/-- The two further comparison inputs are explicit here. Small support is derived. -/
theorem two_inputs (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D I) (b : K ∈ I) (k : Initial D K)
    (base : TA.Square.UAAt D K)
    (strong : ∀ L ∈ I, K ∈ L → Initial D L → Strength D K L) :
    (∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → ProductTest D X X U V) ∧
    TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D :=
  from_inputs w lr ad t b k base strong (fun _ _ o _ u => small lr ad o u)

end
end VerificationMaster.Support
