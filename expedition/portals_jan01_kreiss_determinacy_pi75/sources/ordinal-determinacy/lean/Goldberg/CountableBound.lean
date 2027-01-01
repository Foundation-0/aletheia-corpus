import Goldberg.CountableIndex

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Propagation Pullback.CutTree
variable {n : ℕ}

def FirstLong (D H : Z) :=
  H ∈ D ∧ H.IsOrdinal ∧ ¬ Emb D (initials D H) omegaZ ∧
    ∀ I ∈ H, Emb D (initials D I) omegaZ

theorem first_long (m : ModelsZF D) (dc : DC D) (ad : AD D) (l : LimitBase D L) :
    ∃ H, FirstLong D H ∧ H ⊆ L := by
  obtain ⟨H,⟨h,b⟩,u⟩ := ZFSet.mem_wf.has_min
    {x : Z | x ∈ insert L L ∧ ¬ Emb D (initials D x) omegaZ}
    ⟨L,mem_insert _ _,l.many m dc ad⟩
  have g := isOrdinal_succ l.2.1
  have a : H ∈ D ∧ H ⊆ L := by
    rcases mem_insert_iff.mp h with e|e
    · subst H; exact ⟨l.1,fun _ t => t⟩
    exact ⟨m.trans _ l.1 e,l.2.1.subset_of_mem e⟩
  exact ⟨H,⟨a.1,g.mem h,b,fun _ j => by_contra fun e => u _ ⟨g.mem_trans j h,e⟩ j⟩,a.2⟩

theorem FirstLong.unique (h : FirstLong D H) (b : FirstLong D B) : H = B := by
  rcases h.2.1.mem_trichotomous b.2.1 with t|t|t
  · exact (h.2.2.1 (b.2.2.2 _ t)).elim
  · exact t
  exact (b.2.2.1 (h.2.2.2 _ t)).elim

theorem countable_segment (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) :
    (∃ H, FirstLong D H ∧
      (∀ I ∈ H, TA.Square.UAAt D I) ∧
      (∀ I ∈ H, ∀ J ∈ H, ∀ U V, IsMeasure D I U → IsMeasure D J V →
        ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V)) ∧
    ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D := by
  obtain ⟨L,l,_⟩ := first_unranked w lr ad
  obtain ⟨H,h,b⟩ := first_long lr.1.1 (Sample.dependent w lr) ad l
  obtain ⟨u,v⟩ := below_frontier w lr ad l
  exact ⟨⟨H,h,fun _ i => u _ (b i),fun _ i _ j => v _ (b i) _ (b j)⟩,
    Literature.relative_negative w lr ad⟩

end
end VerificationMaster.Goldberg
