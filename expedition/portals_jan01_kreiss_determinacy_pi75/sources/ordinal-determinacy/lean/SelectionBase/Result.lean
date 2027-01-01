import SelectionBase.Labels
import SupportBase.TraceStep

namespace VerificationMaster.SelectionBase
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback SuslinSelect Classical
variable {W D T X Y I J H K L F G A B C E M R U P s i j k x y z d a b u r w v g : Z}
set_option maxHeartbeats 1400000

theorem conditions (m : ModelsZF D) (ad : AD D) (o : J.IsOrdinal)
    (p : P ∈ D) (t : IsFunc (Cantor D) J P) (s : StrictSuslin D P) :
    ∃ L ∈ D, L.IsOrdinal ∧ ∀ I U, IsMeasure D I U →
      Pullback.Uniform D U P ∧ Fusion.Labels.Family D L U P := by
  obtain ⟨L,d,q⟩ := s.bound m
  refine ⟨_,d.label,d.ord,?_⟩
  intro I U u
  have k := fixed_of_rank d ad o u p t q
  exact ⟨SuslinSelect.uniform m (k.dense m),family m k⟩

/-- The target I may be properly below the norm codomain J.
The one rank presentation works for every measure at I. -/
theorem base (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D K) (b : I ∈ K) (a : Propagation.Initial D I)
    (g : ∀ i ∈ I, Pullback.CutTree.Available D i)
    (p : P ∈ D) (o : J.IsOrdinal) (f : IsFunc (Cantor D) J P)
    (onto : I ⊆ im (Cantor D) (ev P)) (s : StrictSuslin D P) :
    (∀ U V, IsMeasure D I U → IsMeasure D I V → ProductTest D I I U V) ∧
      TA.Square.UAAt D I := by
  obtain ⟨L,k,h,q⟩ := conditions lr.1.1 ad o p f s
  exact Fusion.Labels.base w lr ad t b a (Support.covers lr) g p onto
    fun U u => ⟨(q _ _ u).1,_,k,h,(q _ _ u).2⟩


theorem total (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D K) (b : I ∈ K) (a : omegaZ ∈ I)
    (g : ∀ i ∈ I, Pullback.CutTree.Available D i)
    (p : P ∈ D) (o : J.IsOrdinal) (f : IsFunc (Cantor D) J P)
    (onto : I ⊆ im (Cantor D) (ev P)) (s : StrictSuslin D P) :
    ComparisonStep.Total D I := by
  obtain ⟨L,k,h,q⟩ := conditions lr.1.1 ad o p f s
  apply Fusion.Narrow.total w lr ad t b (Support.covers lr) g
  intro U u
  exact Fusion.Labels.input lr.1.1 u (t.2.1.mem b) a p onto
    (q _ _ u).1 k h (q _ _ u).2

end
end VerificationMaster.SelectionBase
