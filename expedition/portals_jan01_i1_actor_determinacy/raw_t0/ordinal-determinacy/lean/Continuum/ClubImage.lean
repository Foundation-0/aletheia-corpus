import Continuum.Continuous
import Continuum.Substitute
namespace CanonicalContinuum.Cone
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R X S K J H G F T W B D Y E U A C L V p q r i j k x y z a b : Z}
variable {f : Z → Z}
namespace Listing
variable (d : Listing M K C f)
include d


theorem prior (h : i ∈ K) (a : j ∈ i) : f j ∈ f i :=
  d.inc _ (d.ord.isTransitive _ h a) _ h a

theorem closed_forward (s : ImageOn M K C V T f) (v : Omega.Closed K V) :
    Omega.Closed K T := by
  refine ⟨fun _ a => d.club.1 _ (s.incl a),?_,?_⟩
  · intro x a
    obtain ⟨j,b,k,w⟩ := v.2.1 _ a
    exact ⟨_,d.mem b,d.dom_le b k,(s.iff _ b).mpr w⟩
  intro y a l u
  have p := d.club.2.2 _ a l (fun x h => by
    obtain ⟨z,b,t,r⟩ := u _ h
    exact ⟨_,b,t,s.incl r⟩)
  obtain ⟨i,h,rfl⟩ := d.onto _ p
  have high (x) (hx : x ∈ f i) : ∃ j ∈ i, x ∈ f j ∧ j ∈ V := by
    obtain ⟨z,b,t,r⟩ := u _ hx
    obtain ⟨j,hj,rfl⟩ := d.onto _ (s.incl r)
    exact ⟨_,(d.lt hj h).mp b,t,(s.iff _ hj).mp r⟩
  have w : Omega.Unbounded i V := by
    intro j hj
    obtain ⟨k,c,m,r⟩ := high _ (d.prior h hj)
    exact ⟨_,c,(d.lt (d.ord.isTransitive _ h hj) (d.ord.isTransitive _ h c)).mp m,r⟩
  obtain ⟨x,hx,_⟩ := l.1
  obtain ⟨j,hj,_⟩ := high _ hx
  have t : Limit.NoLast i := ⟨⟨_,hj,rfl⟩,fun y b => by
    obtain ⟨z,r,q,_⟩ := w _ b
    exact ⟨_,r,q⟩⟩
  exact (s.iff _ h).mpr (v.2.2 _ h t w)

theorem closed_back (s : ImageOn M K C V T f) (v : Omega.Closed K T) :
    Omega.Closed K V := by
  refine ⟨fun _ a => s.sub a,?_,?_⟩
  · intro x a
    obtain ⟨y,b,l,r⟩ := v.2.1 _ (d.mem a)
    obtain ⟨j,h,rfl⟩ := d.onto _ (s.incl r)
    exact ⟨_,h,(d.lt a h).mp l,(s.iff _ h).mp r⟩
  intro i h l u
  have w : Omega.Unbounded (f i) T := by
    intro x hx
    obtain ⟨j,b,t⟩ := d.continuous h l hx
    obtain ⟨k,a,r,vk⟩ := u _ b
    have hk := d.ord.isTransitive _ h a
    have q := d.inc _ (d.ord.isTransitive _ h b) _ hk r
    exact ⟨_,d.prior h a,(d.ord.mem (d.mem hk)).isTransitive _ q t,(s.iff _ hk).mpr vk⟩
  obtain ⟨j,b,_⟩ := l.1
  have n : Limit.NoLast (f i) := ⟨⟨_,d.prior h b,rfl⟩,fun y hy => by
    obtain ⟨z,r,q,_⟩ := w _ hy
    exact ⟨_,r,q⟩⟩
  exact (s.iff _ h).mp (v.2.2 _ (d.mem h) n w)

theorem push (a : V ∈ M) (b : V ⊆ K) : ∃ T, ImageOn M K C V T f := by
  let T := C.sep fun y => ∃ x ∈ V, pair x y ∈ graphOn K f
  have e : Expressible (fun _ (u : Option (Fin 2) → Z) =>
    ∃ x ∈ u (some 0), pair x (u none) ∈ u (some 1)) := by firstOrder
  have h : T ∈ M := e.sep d.model d.cod ![V,graphOn K f] (by
    intro i; fin_cases i; exact a; exact d.graph)
  refine ⟨T,a,b,h,sep_subset,?_⟩
  intro i hi
  constructor
  · intro k
    obtain ⟨_,j,v,p⟩ := mem_sep.mp k
    exact (d.inj hi (b v) (pair_graphOn.mp p).2).symm ▸ v
  exact fun l => mem_sep.mpr ⟨d.maps _ hi,i,l,pair_graphOn.mpr ⟨hi,rfl⟩⟩

theorem pull (a : T ∈ M) (b : T ⊆ C) : ∃ V, ImageOn M K C V T f := by
  let V := K.sep fun i => ∃ y ∈ T, pair i y ∈ graphOn K f
  have e : Expressible (fun _ (u : Option (Fin 2) → Z) =>
    ∃ y ∈ u (some 0), pair (u none) y ∈ u (some 1)) := by firstOrder
  have h : V ∈ M := e.sep d.model d.dom ![T,graphOn K f] (by
    intro i; fin_cases i; exact a; exact d.graph)
  refine ⟨V,h,sep_subset,a,b,?_⟩
  intro i hi
  refine ⟨fun v => mem_sep.mpr ⟨hi,_,v,pair_graphOn.mpr ⟨hi,rfl⟩⟩,?_⟩
  intro k
  obtain ⟨_,y,v,p⟩ := mem_sep.mp k
  exact (pair_graphOn.mp p).2 ▸ v

end Listing
end
end CanonicalContinuum.Cone
