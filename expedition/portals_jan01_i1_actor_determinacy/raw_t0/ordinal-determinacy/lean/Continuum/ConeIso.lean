import Continuum.CellMap
namespace CanonicalContinuum.Cone
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R X S K J H G F T W B D Y E U A C L V p q r i j k x y z a b : Z}
variable {f : Z → Z}
variable {P : Z}

/-- Literally onto all refinements of B. All parameters of the graph belong to M. -/
structure Iso (M P R B : Z) (f : Z → Z) : Prop where
  base : Base M P R
  at_condition : B ∈ P
  graph : graphOn P f ∈ M
  below : ∀ x ∈ P, relates R (f x) B
  onto : ∀ y, relates R y B → ∃ x ∈ P, f x = y
  inj : ∀ x ∈ P, ∀ y ∈ P, f x = f y → x = y
  le : ∀ x ∈ P, ∀ y ∈ P, relates R (f x) (f y) ↔ relates R x y

namespace Iso
variable (d : Iso M P R B f)
include d

theorem projection : Exact M P R P R f := by
  have b := d.base
  refine ⟨b,b,d.graph,fun _ h => b.left (d.below _ h),?_,?_⟩
  · intro p q l
    exact (d.le _ (b.left l) _ (b.right l)).mpr l
  intro p q hp l
  obtain ⟨x,a,rfl⟩ := d.onto _ (b.chain l (d.below _ hp))
  exact ⟨x,(d.le _ a _ hp).mp l,rfl⟩

theorem recover (g : Generic M P R G) :
    G = readBits P (project P R G f) (graphOn P f) := by
  ext p
  constructor
  · intro h
    have a := g.cond _ h
    exact mem_sep.mpr ⟨a,_,d.projection.image g h,pair_graphOn.mpr ⟨a,rfl⟩⟩
  intro h
  obtain ⟨a,q,k,r⟩ := mem_sep.mp h
  obtain ⟨_,x,v,l⟩ := mem_sep.mp k
  rw [(pair_graphOn.mp r).2] at l
  exact g.upward _ v _ a ((d.le _ (g.cond _ v) _ a).mp l)

theorem same (g : Generic M P R G) :
    extension M (project P R G f) = extension M G := by
  have b := d.base
  have h := d.projection.generic g
  have w := b.ground h
  have u : G ∈ extension M (project P R G f) := by
    have v := read_mem (b.zf h) (w b.order.conditions) (b.generic_mem h) (w d.graph)
    rwa [← d.recover g] at v
  ext z
  exact ⟨fun k => evaluations_subset (eval_extension _ _) (b.zf g) (b.ground g) (d.projection.inside g) k,
    fun k => evaluations_subset (eval_extension _ _) (b.zf h) w u k⟩

theorem through (g : Generic M P R G) :
    ∃ H, Generic M P R H ∧ B ∈ H ∧ extension M H = extension M G := by
  obtain ⟨p,a⟩ := g.nonempty
  exact ⟨_,d.projection.generic g,mem_sep.mpr ⟨d.at_condition,p,a,d.below _ (g.cond _ a)⟩,d.same g⟩

end Iso
end
end CanonicalContinuum.Cone
