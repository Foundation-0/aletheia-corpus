import Goldberg.BoundedSupport

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Propagation Pullback.CutTree
variable {n : ℕ}

theorem finite_segment (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) :
    omegaLimit D ∈ D ∧ (omegaLimit D).IsOrdinal ∧
    (∃ H ∈ D, Hart D (omegaLimit D) H ∧
      (∀ I ∈ H, TA.Square.UAAt D I) ∧
      (∀ I ∈ H, ∀ J ∈ H, ∀ U V, IsMeasure D I U → IsMeasure D J V →
        ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V)) ∧
    ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D := by
  have m := lr.1.1
  obtain ⟨H,d,h⟩ := hart_exists m (limit_old m)
  exact ⟨limit_old m,limit_ord m,⟨_,d,h,below_limit_successor w lr ad h d⟩,
    Literature.relative_negative w lr ad⟩

theorem finite_cuts (m : ModelsZF D) (dc : DC D) (ad : AD D) (a : I ∈ omegaLimit D) :
    Available D I := by
  obtain ⟨n,j⟩ := in_limit.mp a
  have i := m.trans _ (aleph_old m n) j
  exact CommonBase.downward m i
    (emb_of_fn m i (q := fun x => x) (by model) (fun _ v => (aleph_ord m n).mem_trans v j)
      (fun _ _ _ _ y => y)) (aleph_cut m dc ad n)

theorem first_bound (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D T) (b : K ∈ T) (h : CommonBase.First D K) :
    omegaLimit D ⊆ K ∧ ¬ (∃ P, RankedCover D K P) := by
  have m := lr.1.1
  have o := t.2.1.mem b
  have d := Sample.dependent w lr
  exact ⟨(o.notMem_iff_subset (limit_ord m)).mp (fun e => h.2 (finite_cuts m d ad e)),
    fun ⟨_,p⟩ => h.2 (cut_ranked m d ad (m.trans _ t.1 b) o p)⟩

end
end VerificationMaster.Goldberg
