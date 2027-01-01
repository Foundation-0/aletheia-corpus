import Goldberg.CountableBound

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Propagation Pullback.CutTree
variable {n : ℕ}

theorem remaining (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D T) (o : H.IsOrdinal) (s : ∀ I ∈ H, TA.Square.UAAt D I) :
    OrdinalUA D ↔ ∀ X ∈ T, H ⊆ X → Initial D X → TA.Square.UAAt D X := by
  have m := lr.1.1
  constructor
  · intro q X x _ _
    exact (ua_at_iff m (m.trans _ t.1 x)).mpr (q X (m.trans _ t.1 x) (t.2.1.mem x))
  obtain ⟨K,k⟩ := first_uncountable m
  intro u
  apply (CommonBase.remaining w lr ad k t).mpr
  intro X x _ i
  by_cases e : X ∈ H
  · exact s X e
  exact u _ x (((t.2.1.mem x).notMem_iff_subset o).mp e) i

theorem residual (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) :
    ∃ L ∈ D, LimitBase D L ∧
      (∀ I ∈ L, Pullback.CutTree.Available D I) ∧
      (∀ I ∈ L, TA.Square.UAAt D I) ∧
      (∀ I ∈ L, ∀ J ∈ L, ∀ U V, IsMeasure D I U → IsMeasure D J V →
        ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V) ∧
      (∀ T, Theta D T → (OrdinalUA D ↔ ∀ X ∈ T, L ⊆ X → Initial D X → TA.Square.UAAt D X)) ∧
      ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D := by
  obtain ⟨L,l,_⟩ := first_unranked w lr ad
  have m := lr.1.1
  have d := Sample.dependent w lr
  obtain ⟨p,q⟩ := below_frontier w lr ad l
  refine ⟨_,l.1,l,?_,p,q,fun _ t => remaining w lr ad t l.2.1 p,
    Literature.relative_negative w lr ad⟩
  intro I i
  obtain ⟨H,h,a,_⟩ := l.higher m d ad i
  obtain ⟨P,r⟩ := l.2.2.2.1 H h ⟨_,a⟩
  have e := m.trans _ l.1 i
  exact CommonBase.downward m e
    (emb_of_fn m e (q := fun x => x) (by model)
      (fun _ t => (l.2.1.mem h).mem_trans t a) fun _ _ _ _ t => t)
    (cut_ranked m d ad (m.trans _ l.1 h) (l.2.1.mem h) r)

end
end VerificationMaster.Goldberg
