import Sample.Result
import SelectionBase.Result
import CutRanks.Criterion
import CutRanks.Exact

namespace VerificationMaster.CommonBase
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

open Literature.Game Literature.CodesAD Literature.Pullback
/-- All ranks here refer to a single map on Cantor reals.
Its codomain can contain extra ordinals. -/
theorem total (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D T) (k : K ∈ T) (c : Initial D K)
    (g : ∀ i ∈ K, CutTree.Available D i)
    (p : P ∈ D) (o : J.IsOrdinal) (f : IsFunc (Cantor D) J P)
    (onto : K ⊆ im (Cantor D) (ev P)) (s : SuslinSelect.StrictSuslin D P) :
    ComparisonStep.Total D K := by
  obtain ⟨L,l,h,q⟩ := SelectionBase.conditions lr.1.1 ad o p f s
  apply Fusion.Narrow.total w lr ad t k (Support.covers lr) g
  intro U u
  obtain ⟨a,e⟩ := q K U u
  exact Fusion.Labels.input lr.1.1 u (t.2.1.mem k) c.1 p onto a l h e

theorem high (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D T) (k : K ∈ T) (c : Initial D K) (e : Sample.Fits D T K) :
    ∀ L ∈ T, ∃ N J B, OrdinalPower D K N J B ∧ L ∈ J :=
  heights w lr ad t k c fun _ l r =>
    Sample.realize lr.1.1 ad t (Sample.dependent w lr) k e l r

theorem ranking (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D T) (k : K ∈ T) (c : Initial D K)
    (g : ∀ i ∈ K, CutTree.Available D i)
    (p : P ∈ D) (o : J.IsOrdinal) (f : IsFunc (Cantor D) J P)
    (onto : K ⊆ im (Cantor D) (ev P)) (s : SuslinSelect.StrictSuslin D P)
    (e : Sample.Fits D T K) : Ranked D K T :=
  CutRanks.exact_rank w lr ad t k c (fun i b _ => g i b) (high w lr ad t k c e)
    (total w lr ad t k c g p o f onto s)

end
end VerificationMaster.CommonBase
