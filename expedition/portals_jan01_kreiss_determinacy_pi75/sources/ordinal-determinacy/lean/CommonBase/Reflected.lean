import CommonBase.Result
import CutRanks.Reflection
import CutRanks.Countable

namespace VerificationMaster.CommonBase
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

theorem reflected (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D T) (k : K ∈ T) (h : First D K)
    (u : Presentation D K) (e : Sample.Fits D T K) (a : CutRanks.Reflect D K) :
    (∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → ProductTest D X X U V) ∧
      TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D := by
  have m := lr.1.1
  have y := m.trans _ t.1 k
  have v := t.2.1.mem k
  have c := initial m y v h (CutRanks.countable m)
  obtain ⟨P,p,J,o,f,q,s⟩ := u
  have d := total w lr ad t k c h.1 p o f q s
  have b := CutRanks.reflected_lr w lr t k c d (fun i l _ => h.1 i l) a
  exact Sample.from_base w lr ad t k c b d e

theorem no_earlier (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D T) (h : First D K) (i : I ∈ T) (c : Initial D I)
    (a : I ∈ K) : ¬ Sample.Fits D T I :=
  fun f => failure w lr ad t i c f (h.1 _ a)

end
end VerificationMaster.CommonBase
