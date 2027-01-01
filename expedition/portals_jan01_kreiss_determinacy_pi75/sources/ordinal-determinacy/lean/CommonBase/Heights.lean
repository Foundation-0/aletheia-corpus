import CommonBase.Low
import Literature.HeightTree

namespace VerificationMaster.CommonBase
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

open Literature.Heights

theorem tree (m : ModelsZF D) (k : OmegaOne D K) :
    SuslinSelect.Closed D K (Heights.tree D K) := by
  refine ⟨k.old,k.ord,tree_mem m k,sep_subset,?_⟩
  intro x a y b t h lim
  exact tree_limit m a b h lim

theorem strict (m : ModelsZF D) (k : OmegaOne D K)
    (q : ∀ x ∈ Cantor D, ev P x = height D K x) :
    SuslinSelect.StrictSuslin D P := by
  refine ⟨K,_,tree m k,?_⟩
  intro x a y b
  change ev P x ∈ ev P y ↔ _
  rw [q _ a,q _ b]
  exact projects m k a b

theorem present (m : ModelsZF D) (k : OmegaOne D K)
    (s : ∀ i ∈ K, ∃ x ∈ Cantor D, height D K x = i) :
    Presentation D K := by
  let p := graphOn (Cantor D) (height D K)
  have q : ∀ x ∈ Cantor D, ev p x = height D K x := fun _ e => ev_graph e
  refine ⟨p,graph_mem m (cantor_mem m) (height_fn m k.old),insert K K,
    isOrdinal_succ k.ord,graph_fn ?_,?_,strict m k q⟩
  · intro x _
    exact mem_insert_iff.mpr (((height_ord (x := x) (D := D) k.ord).subset_iff_eq_or_mem k.ord).mp
      (height_le k.ord))
  intro i a
  obtain ⟨x,h,rfl⟩ := s i a
  exact im_iff.mpr ⟨_,h,q _ h⟩

end
end VerificationMaster.CommonBase
