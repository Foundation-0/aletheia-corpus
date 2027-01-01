import CutRanks.Obstruction
import CutRanks.Exact

namespace VerificationMaster.CutRanks
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Literature.Pullback Literature.Pullback.CutTree Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r R E S s t : Z}
set_option maxHeartbeats 1900000

/-- No theorem can give small orders at every covered initial ordinal
from these downward-persistent data, provided such a base above omega-one
exists. One may keep every property of P, e.g. strict Suslinity, unchanged. -/
theorem lower_obstruction (m : ModelsZF D) (ad : AD D)
    (t : Theta D T) (l : OmegaOne D L) (b : L ∈ I) (i' : I ∈ T)
    (c : Initial D I) (d : Trichotomy D I)
    (g : ∀ i ∈ I, Available D i) (onto : I ⊆ im (Cantor D) (ev P)) :
    ∃ K ∈ T, Hart D L K ∧ Initial D K ∧ Trichotomy D K ∧
      (∀ i ∈ K, Available D i) ∧ K ⊆ im (Cantor D) (ev P) ∧
      ¬ Exclusion.SmallOrders D K := by
  obtain ⟨K,k,h⟩ := hart_exists m l.old
  have o := t.2.1.mem i'
  have z := (o.notMem_iff_subset h.1).mp (fun w => c.2 _ b (h.2.2 _ w))
  obtain ⟨a,_,_,v⟩ := omega_two m ad l k h
  refine ⟨K,h.1.mem_of_subset_of_mem t.2.1 z i',h,a,?_,fun _ w => g _ (z w),
    fun _ w => onto (z w),v⟩
  rcases (h.1.subset_iff_eq_or_mem o).mp z with e|e
  · rwa [e]
  exact trichotomy_below m (m.trans _ t.1 i') o d e

/-- For a prescribed base, the residual cardinal condition may replace
all gap-free lower rank data. -/
theorem small_lr (w : ModelsZFC W) (lr : IsLR W D) (t : Theta D T)
    (k : K ∈ T) (c : Initial D K) (d : Trichotomy D K) :
    Exclusion.SmallOrders D K ↔ Thin D K :=
  small_iff lr.1.1 (ComparisonStep.dependent w lr (Support.covers lr))
    (lr.1.1.trans _ t.1 k) (t.2.1.mem k) c d

end
end VerificationMaster.CutRanks
