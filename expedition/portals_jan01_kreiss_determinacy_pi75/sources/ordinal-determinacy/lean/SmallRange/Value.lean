import SmallRange.Formula

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

namespace Frame
variable (w : Frame M I K U)
include w

theorem image_order (a : X ∈ M) (t : X.IsTransitive)
    {j : Z → Z} (c : Lift.Collapse M (rows M I K X) (edges U (rows M I K X)) Y j) :
    Y = w.up X := by
  ext y
  rw [c.range,w.member a]
  apply exists_congr
  intro F
  apply and_congr_right
  intro f
  have d : Node M I K U F (j F) := ⟨X,a,t,f,Y,j,c,rfl⟩
  rw [d.agree w (w.node (row_rep w.model a f)) (Same.refl w _)]

theorem computed (a : X ∈ M) (t : X.IsTransitive) :
    Test.Value M I K U X (w.up X) := by
  have m := w.model
  let S := rows M I K X
  have s := rows_mem m w.dom w.index a
  obtain ⟨Y,j,c⟩ := Lift.collapse w.zfc s (edges_mem m w.law.internal s) (w.founded _)
  rw [←w.image_order a t c]
  refine ⟨S,s,(Test.set_iff m w.dom w.index a s).mpr rfl,_,c.graph,
    ⟨graph_fn (fun _ e => c.maps e),?_,?_⟩,?_⟩
  · intro y h
    obtain ⟨_,f,rfl⟩ := (c.range _).mp h
    exact ⟨_,f,pair_graphOn.mpr ⟨f,rfl⟩⟩
  · intro F f y _ e x b
    obtain rfl := (pair_graphOn.mp e).2
    obtain ⟨G,g,h,rfl⟩ := (c.members _ f _).mp b
    exact ⟨_,g,(Test.less_iff w.law g f).mpr ((edge f g).mp h),pair_graphOn.mpr ⟨g,rfl⟩⟩
  intro F f y _ e H h x _ l d
  obtain rfl := (pair_graphOn.mp e).2
  obtain rfl := (pair_graphOn.mp d).2
  exact (c.members _ f _).mpr ⟨_,h,(edge f h).mpr ((Test.less_iff w.law h f).mp l),rfl⟩

theorem decode (a : X ∈ M) (t : X.IsTransitive) (b : Y ∈ M)
    (v : Test.Value M I K U X Y) : Y = w.up X := by
  obtain ⟨S,s,d,G,g,⟨h,r,o⟩,q⟩ := v
  obtain rfl := (Test.set_iff w.model w.dom w.index a s).mp d
  have e : graphOn (rows M I K X) (ev G) = G := by
    ext z
    constructor
    · intro k
      obtain ⟨_,l,rfl⟩ := mem_graphOn.mp k
      exact entry h l
    intro k
    obtain ⟨_,l,_,_,rfl⟩ := mem_prod.mp (h.1 k)
    exact pair_graphOn.mpr ⟨l,(ev_eq (isFunc_iff.mp h).2.1 k).symm⟩
  refine w.image_order a t (j := ev G) ⟨b,e.symm ▸ g,?_,?_⟩
  · intro y
    constructor
    · intro x
      obtain ⟨_,i,j⟩ := r _ x
      exact ⟨_,i,ev_eq (isFunc_iff.mp h).2.1 j⟩
    rintro ⟨_,i,rfl⟩
    exact value h i
  intro F f x
  constructor
  · intro k
    obtain ⟨H,l,p,r⟩ := o _ f _ (value h f) (entry h f) _ k
    exact ⟨_,l,(edge f l).mpr ((Test.less_iff w.law l f).mp p),ev_eq (isFunc_iff.mp h).2.1 r⟩
  rintro ⟨_,l,p,rfl⟩
  exact q _ f _ (value h f) (entry h f) _ l _ (value h l)
    ((Test.less_iff w.law l f).mpr ((edge f l).mp p)) (entry h l)
end Frame

end
end VerificationMaster.SmallRange
