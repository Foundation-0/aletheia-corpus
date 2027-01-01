import Sample.Binary
import Exclusion.Exact
import RealTest.Result

namespace VerificationMaster.Sample
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

def Fits (D T K : Z) :=
  RealTest.Approximates D K (tuples D T) (tests D) test left

theorem large (lr : IsLR W D) (ad : AD D) (t : Theta D T) :
    ∃ b ∈ T, ∀ K ∈ T, Initial D K → b ∈ K → Fits D T K := by
  have m := lr.1.1
  exact RealTest.approximate_ad lr ad t (tuples_old m t.1) (tests_small m).1 (tests_small m).2
    (test_pred m) (left_fn m) (fun _ e => size_mem e)

theorem realize (m : ModelsZF D) (ad : AD D) (t : Theta D T) (dc : DC D)
    (k : K ∈ T) (f : Fits D T K) (l : L ∈ T) (v : omegaZ ∈ L) :
    Rich D K L := by
  obtain ⟨x,a,b⟩ := data_exist m ad t l v
  obtain ⟨M,u,F,c,g,h⟩ := f _ a
  have w : Copy D T K x M F := ⟨m,t,k,u,c,g,h⟩
  have d := m.trans _ (tuples_old m t.1) a
  have e := m.trans _ t.1 l
  obtain ⟨p,q⟩ := w.points d e b
  exact ⟨_,_,_,p,q,w.table dc d e b,w.binary b e⟩

theorem dependent (w : ModelsZFC W) (lr : IsLR W D) : DC D :=
  ComparisonStep.dependent w lr (Support.covers lr)

theorem above (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D T) :
    ∃ b ∈ T, ∀ K ∈ T, Initial D K → b ∈ K →
      ∀ L ∈ T, ∃ M J G, OrdinalPower D K M J G ∧ L ∈ J := by
  obtain ⟨_,y,v⟩ := large lr ad t
  exact ⟨_,y,fun _ k i e => heights w lr ad t k i fun _ l r =>
    realize lr.1.1 ad t (dependent w lr) k (v _ k i e) l r⟩

theorem from_tables (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D T)
    (k : K ∈ T) (i : Initial D K) (s : SmallOrders D K)
    (a : ComparisonStep.Total D K) (v : ∀ L ∈ T, omegaZ ∈ L → Rich D K L) :
    (∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → ProductTest D X X U V) ∧
      TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D := by
  have m := lr.1.1
  have d := dependent w lr
  have b := (ComparisonStep.of_total m d (m.trans _ t.1 k) (t.2.1.mem k) i a).2
  have r : Ranked D K T := exact_rank m d ad t k i s (heights w lr ad t k i v) a
  exact from_rank w lr ad t k i b s r fun _ l _ j => (v _ l j.1).presentation

theorem from_base (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D T)
    (k : K ∈ T) (i : Initial D K) (s : SmallOrders D K)
    (a : ComparisonStep.Total D K) (p : Fits D T K) :
    (∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → ProductTest D X X U V) ∧
      TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D :=
  from_tables w lr ad t k i s a (fun _ l u => realize lr.1.1 ad t (dependent w lr) k p l u)

end
end VerificationMaster.Sample
