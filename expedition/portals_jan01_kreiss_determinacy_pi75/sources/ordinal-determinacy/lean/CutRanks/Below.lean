import CutRanks.Terminal
import CutRanks.Restrict
import Exclusion.Order
import Exclusion.Labels
import SupportBase.TraceStep
import Literature.Dependent

namespace VerificationMaster.CutRanks
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Literature.Pullback Literature.Pullback.CutTree Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r R E S s t : Z}
set_option maxHeartbeats 1900000

/-- The exact gap-free rank graph on a fixed ordinal. -/
def Chart (D i J r : Z) :=
  TA.Index (measures D i) J r ∧
  (∀ j ∈ J, ∃ N ∈ measures D i, ev r N = j) ∧
  ∀ P Q, IsMeasure D i P → IsMeasure D i Q → (Ketonen D i P Q ↔ ev r P ∈ ev r Q)

def Games (D K : Z) := ∀ i ∈ K, i.Nonempty → Available D i

theorem image_lt (m : ModelsZF D) (t : Theta D T)
    (o : J.IsOrdinal) (s : J.Nonempty → ImageOf D (Cantor D) J) : J ∈ T := by
  by_contra h
  have sub := (o.notMem_iff_subset t.2.1).mp h
  obtain ⟨x,b⟩ := t.2.2.1
  obtain ⟨F,a,_,onto⟩ := s ⟨_,sub b⟩
  apply t.2.2.2.1
  apply image_fn m (cantor_mem m) (f := fun z => if ev F z ∈ T then ev F z else x)
    (by have c := t.1; have d := m.trans _ c b; model)
  · intro z _
    split
    · assumption
    exact b
  intro y l
  obtain ⟨z,k,v⟩ := onto _ (sub l)
  exact ⟨_,k,by simp only [v,l,↓reduceIte]⟩

theorem chart_lt (m : ModelsZF D) (t : Theta D T) (dc : LocalDC D)
    (i' : i ∈ D) (g : i.Nonempty → Available D i)
    (r' : r ∈ D) (d : Chart D i J r) : J ∈ T := by
  apply image_lt m t d.1.ord
  rintro ⟨j,b⟩
  obtain ⟨N,n,_⟩ := d.2.1 _ b
  have u := (measures_iff.mp n).domain
  exact (real_index m dc i' u (g u)).comp m (cantor_mem m) ⟨_,r',d.1.fn,d.2.1⟩

theorem below (m : ModelsZF D) (dc : DC D) (t : Theta D T)
    (k : K ∈ D) (o : K.IsOrdinal) (d : Trichotomy D K) (g : Games D K) :
    ∀ i ∈ K, ∃ J ∈ T, ∃ r ∈ D, Chart D i J r := by
  intro i a
  have b := m.trans _ k a
  obtain ⟨J,_,r,r',c⟩ := Exclusion.index m dc b (o.mem a) (trichotomy_below m k o d a)
  exact ⟨J,chart_lt m t (fun _ h _ => dc _ h) b (g i a) r' c,_,r',c⟩

theorem below_lr (w : ModelsZFC W) (lr : IsLR W D) (t : Theta D T)
    (k : K ∈ D) (o : K.IsOrdinal) (d : Trichotomy D K) (g : Games D K) :
    ∀ i ∈ K, ∃ J ∈ T, ∃ r ∈ D, Chart D i J r :=
  below lr.1.1 (ComparisonStep.dependent w lr (Support.covers lr)) t k o d g

end
end VerificationMaster.CutRanks
