import Continuum.Compact
namespace CanonicalContinuum.Rebuild
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R K J H G F T W B D X Y V E U A C p q r i j k x y z : Z}

/-- On reversing the order of compact elements, the required points
have a greatest strict predecessor. This definition uses only the order. -/
def Point (M : Z) (P : Z → Prop) (le : Z → Z → Prop) (p : Z) :=
  Compact M P le p ∧ ∃ q, Compact M P le q ∧ le p q ∧ ¬ le q p ∧
    ∀ r, Compact M P le r → le p r → ¬ le r p → le q r

def vertex (M I R i : Z) := principal M I R (sectionOf I R i)

def HasPredecessor (M I R J : Z) :=
  ∃ H, Region M I R H ∧ H ⊆ J ∧ ¬ J ⊆ H ∧
    ∀ K, Region M I R K → K ⊆ J → ¬ J ⊆ K → K ⊆ H


local notation "Fil" => AllFilters M I R
local notation "Pr" => principal M I R
namespace OrderData
variable (d : OrderData M I R)
include d

theorem principal_point (j : Region M I R J) :
    Point M Fil inclusionLE (Pr J) ↔ HasPredecessor M I R J := by
  constructor
  · rintro ⟨_,q,t,v,w,u⟩
    obtain ⟨H,h,rfl⟩ := d.compact_iff.mp t
    refine ⟨H,h,(d.reverse j h).mp v,fun p => w ((d.reverse h j).mpr p),?_⟩
    intro K k s b
    exact (d.reverse h k).mp (u _ (d.principal_compact k) ((d.reverse j k).mpr s)
      (fun l => b ((d.reverse k j).mp l)))
  rintro ⟨H,h,s,b,t⟩
  refine ⟨d.principal_compact j,_,d.principal_compact h,(d.reverse j h).mpr s,
    fun v => b ((d.reverse h j).mp v),?_⟩
  intro r v l e
  obtain ⟨K,k,rfl⟩ := d.compact_iff.mp v
  exact (d.reverse h k).mpr (t K k ((d.reverse j k).mp l) (fun i => e ((d.reverse k j).mpr i)))

theorem section_predecessor (a : i ∈ I) : HasPredecessor M I R (sectionOf I R i) := by
  have j := d.section_mem a
  let H := sectionOf I R i \ {i}
  have m := d.base.model
  have sub : H ⊆ sectionOf I R i := fun _ v => (mem_sdiff.mp v).1
  have low : Lower R H := by
    intro x y k l
    refine mem_sdiff.mpr ⟨j.2.2 (sub k) l,?_⟩
    intro p
    have e := mem_singleton.mp p
    subst y
    exact (mem_sdiff.mp k).2 (mem_singleton.mpr (d.anti (mem_sep.mp (sub k)).2 l))
  refine ⟨H,⟨m.difference j.1 (m.sing (d.base.point a)),fun _ h => j.2.1 (sub h),low⟩,sub,
    fun s => (mem_sdiff.mp (s (d.section_self a))).2 (mem_singleton.mpr rfl),?_⟩
  intro K k s v x hx
  exact mem_sdiff.mpr ⟨s hx,fun e => v ((d.section_le a k).mpr ((mem_singleton.mp e) ▸ hx))⟩

theorem predecessor_iff (j : Region M I R J) :
    HasPredecessor M I R J ↔ ∃ i ∈ I, J = sectionOf I R i := by
  constructor
  · rintro ⟨H,_,_,n,w⟩
    have x : ∃ i ∈ J, i ∉ H := by
      by_contra k
      exact n (fun i a => Classical.byContradiction fun p => k ⟨i,a,p⟩)
    obtain ⟨i,a,b⟩ := x
    have hi := j.2.1 a
    have v := (d.section_le hi j).mpr a
    have l : J ⊆ sectionOf I R i :=
      Classical.byContradiction fun p => b (w _ (d.section_mem hi) v p (d.section_self hi))
    exact ⟨i,hi,ZFSet.ext fun _ => ⟨fun t => l t,fun t => v t⟩⟩
  rintro ⟨_,i,rfl⟩
  exact d.section_predecessor i

theorem point_iff :
    Point M Fil inclusionLE p ↔ ∃ i ∈ I, p = vertex M I R i := by
  constructor
  · intro k
    obtain ⟨J,j,rfl⟩ := d.compact_iff.mp k.1
    obtain ⟨i,a,rfl⟩ := (d.predecessor_iff j).mp ((d.principal_point j).mp k)
    exact ⟨i,a,rfl⟩
  rintro ⟨i,h,rfl⟩
  exact (d.principal_point (d.section_mem h)).mpr (d.section_predecessor h)

theorem vertex_order (a : i ∈ I) (b : j ∈ I) :
    vertex M I R j ⊆ vertex M I R i ↔ relates R i j :=
  (d.reverse (d.section_mem b) (d.section_mem a)).trans (d.emb a b)

theorem reconstruct :
    (∀ i ∈ I, Point M Fil inclusionLE (vertex M I R i)) ∧
    (∀ i ∈ I, ∀ j ∈ I, relates R i j ↔ vertex M I R j ⊆ vertex M I R i) ∧
    ∀ p, Point M Fil inclusionLE p → ∃! i, i ∈ I ∧ p = vertex M I R i := by
  refine ⟨fun _ i => d.point_iff.mpr ⟨_,i,rfl⟩,fun _ a _ b => (d.vertex_order a b).symm,?_⟩
  intro p h
  obtain ⟨i,a,rfl⟩ := d.point_iff.mp h
  refine ⟨i,⟨a,rfl⟩,?_⟩
  rintro j ⟨b,e⟩
  exact d.anti ((d.vertex_order b a).mp (fun _ v => e ▸ v))
    ((d.vertex_order a b).mp (fun _ v => e.symm ▸ v))

end OrderData
end
end CanonicalContinuum.Rebuild
