import Goldberg.FitTables

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000


theorem all_ordinals (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) :
    (∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → ProductTest D X X U V) ∧
      TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D := by
  obtain ⟨_,t,_⟩ := theta_exists lr.1.1
  exact from_first_fits w lr ad t (first_fits w lr ad t)

theorem goldberg420 : Boundary.Goldberg420 :=
  fun _ _ w lr ad => (all_ordinals w lr ad).1

theorem ordinal_ua (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) :
    OrdinalUA D := (all_ordinals w lr ad).2.2.1

theorem relative (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) :
    TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D :=
  (all_ordinals w lr ad).2

theorem ordinal_pair (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (a : I.IsOrdinal) (b : J.IsOrdinal) (u : IsMeasure D I U) (v : IsMeasure D J V) :
    ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V := by
  have m := lr.1.1
  have k : ∃ K ∈ D, K.IsOrdinal ∧ I ⊆ K ∧ J ⊆ K :=
    (a.subset_total b).elim
      (fun s => ⟨_,dom v,b,s,fun _ h => h⟩) (fun s => ⟨_,dom u,a,fun _ h => h,s⟩)
  obtain ⟨_,e,o,i,j⟩ := k
  exact CommonBase.lift m e (goldberg420 _ _ w lr ad _ e o) u v
    ⟨_,u.unit,emb_of_fn m (dom u) (q := fun x => x) (by model)
      (fun _ h => i h) fun _ _ _ _ t => t⟩
    ⟨_,v.unit,emb_of_fn m (dom v) (q := fun x => x) (by model)
      (fun _ h => j h) fun _ _ _ _ t => t⟩

end
end VerificationMaster.Goldberg
