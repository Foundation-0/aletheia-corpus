import Goldberg.Unbounded

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Propagation Pullback.CutTree
variable {n : ℕ}

theorem below_frontier (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (l : LimitBase D L) :
    (∀ I ∈ L, TA.Square.UAAt D I) ∧
    (∀ I ∈ L, ∀ J ∈ L, ∀ U V, IsMeasure D I U → IsMeasure D J V →
      ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V) := by
  have m := lr.1.1
  have dc := Sample.dependent w lr
  have o := l.2.1
  have t (I J U V) (i : I ∈ L) (j : J ∈ L) (u : IsMeasure D I U) (v : IsMeasure D J V) :
      ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V := by
    obtain ⟨X,x,a,b⟩ : ∃ X ∈ L, I ⊆ X ∧ J ⊆ X := by
      by_cases h : I ∈ J
      · exact ⟨_,j,(o.mem j).subset_of_mem h,fun _ v => v⟩
      exact ⟨_,i,fun _ v => v,((o.mem i).notMem_iff_subset (o.mem j)).mp h⟩
    obtain ⟨H,h,k,z⟩ := l.higher m dc ad x
    obtain ⟨P,p⟩ := l.2.2.2.1 H h ⟨_,k⟩
    have q := m.trans _ l.1 h
    exact CommonBase.lift m q (base_ranked w lr ad q (o.mem h) z p).1 u v
      ⟨_,u.unit,emb_of_fn m (dom u) (q := fun x => x) (by model)
        (fun _ e => (o.mem h).mem_trans (a e) k) fun _ _ _ _ e => e⟩
      ⟨_,v.unit,emb_of_fn m (dom v) (q := fun x => x) (by model)
        (fun _ e => (o.mem h).mem_trans (b e) k) fun _ _ _ _ e => e⟩
  exact ⟨fun _ i => (ua_at_iff m (m.trans _ l.1 i)).mpr fun _ _ u v => (t _ _ _ _ i i u v).2.1,
    fun _ i _ j _ _ => t _ _ _ _ i j⟩

theorem countable_indices (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (i : I.IsOrdinal) (j : J.IsOrdinal)
    (a : Emb D (initials D I) omegaZ) (b : Emb D (initials D J) omegaZ) :
    TA.Square.UAAt D I ∧ TA.Square.UAAt D J ∧
    ∀ U V, IsMeasure D I U → IsMeasure D J V →
      ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V := by
  obtain ⟨L,l,_⟩ := first_unranked w lr ad
  have v {X : Z} := l.below (I := X) lr.1.1 (Sample.dependent w lr) ad
  have p := below_frontier w lr ad l
  exact ⟨p.1 _ (v i a),p.1 _ (v j b),p.2 _ (v i a) _ (v j b)⟩

end
end VerificationMaster.Goldberg
