import Continuum.Index
namespace CanonicalContinuum.Rebuild
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R K J H G F T W B D X Y V E U A C p q r i j k x y z : Z}

variable {P Q : Z → Prop} {l r' : Z → Z → Prop} {f : Z → Z}

/-- The order map is allowed to be an external presentation, but both
the image and inverse image of each internal family must be internal. -/
structure Transport (M : Z) (P Q : Z → Prop) (l r : Z → Z → Prop) (f : Z → Z) : Prop where
  points : ∀ x, P x → Q (f x)
  onto : ∀ y, Q y → ∃ x, P x ∧ y = f x
  order : ∀ x, P x → ∀ y, P y → (r (f x) (f y) ↔ l x y)
  images : ∀ X ∈ M, (∀ x ∈ X, P x) →
    ∃ Y ∈ M, ∀ y, y ∈ Y ↔ ∃ x ∈ X, y = f x
  inverse : ∀ Y ∈ M, (∀ y ∈ Y, Q y) →
    ∃ X ∈ M, ∀ x, x ∈ X ↔ P x ∧ f x ∈ Y

namespace Transport
variable (e : Transport M P Q l r' f)
include e

theorem push (u : DirectedSet P l X) (v : Join P l X z)
    (h : ∀ y, y ∈ Y ↔ ∃ x ∈ X, y = f x) :
    DirectedSet Q r' Y ∧ Join Q r' Y (f z) := by
  obtain ⟨t,a⟩ := u.nonempty
  have im : ∀ x ∈ X, f x ∈ Y := fun _ j => (h _).mpr ⟨_,j,rfl⟩
  refine ⟨⟨⟨_,im _ a⟩,?_,?_⟩,e.points _ v.point,?_,?_⟩
  · intro i hi
    obtain ⟨x,o,rfl⟩ := (h _).mp hi
    exact e.points _ (u.points _ o)
  · intro i hi j hj
    obtain ⟨x,a,rfl⟩ := (h _).mp hi
    obtain ⟨y,b,rfl⟩ := (h _).mp hj
    obtain ⟨k,c,p,q⟩ := u.pair _ a _ b
    exact ⟨_,im _ c,(e.order _ (u.points _ a) _ (u.points _ c)).mpr p,
      (e.order _ (u.points _ b) _ (u.points _ c)).mpr q⟩
  · intro i hi
    obtain ⟨x,p,rfl⟩ := (h _).mp hi
    exact (e.order _ (u.points _ p) _ v.point).mpr (v.upper _ p)
  intro y hy r
  obtain ⟨x,b,rfl⟩ := e.onto _ hy
  exact (e.order _ v.point _ b).mpr (v.least _ b fun _ a =>
    (e.order _ (u.points _ a) _ b).mp (r _ (im _ a)))

theorem pull (a : P z) (u : DirectedSet Q r' Y) (v : Join Q r' Y (f z))
    (h : ∀ x, x ∈ X ↔ P x ∧ f x ∈ Y) :
    DirectedSet P l X ∧ Join P l X z := by
  have pre : ∀ y ∈ Y, ∃ x ∈ X, y = f x := by
    intro y hy
    obtain ⟨x,p,rfl⟩ := e.onto _ (u.points _ hy)
    exact ⟨x,(h _).mpr ⟨p,hy⟩,rfl⟩
  obtain ⟨y,t⟩ := u.nonempty
  obtain ⟨x,p,_⟩ := pre _ t
  refine ⟨⟨⟨x,p⟩,fun _ w => ((h _).mp w).1,?_⟩,a,?_,?_⟩
  · intro i hi j hj
    obtain ⟨b,c⟩ := (h _).mp hi
    obtain ⟨d,g⟩ := (h _).mp hj
    obtain ⟨k,q,w,r⟩ := u.pair _ c _ g
    obtain ⟨s,i,rfl⟩ := pre _ q
    have l' := ((h _).mp i).1
    exact ⟨s,i,(e.order _ b _ l').mp w,(e.order _ d _ l').mp r⟩
  · intro i hi
    obtain ⟨b,c⟩ := (h _).mp hi
    exact (e.order _ b _ a).mp (v.upper _ c)
  intro i hi s
  refine (e.order _ a _ hi).mp (v.least _ (e.points _ hi) ?_)
  intro j hj
  obtain ⟨k,c,rfl⟩ := pre _ hj
  exact (e.order _ ((h _).mp c).1 _ hi).mpr (s _ c)

theorem compact (a : P p) : Compact M Q r' (f p) ↔ Compact M P l p := by
  constructor
  · rintro ⟨_,t⟩
    refine ⟨a,?_⟩
    intro X hx u z v k
    obtain ⟨Y,hy,h⟩ := e.images _ hx u.points
    obtain ⟨r,s⟩ := e.push u v h
    obtain ⟨y,i,j⟩ := t _ hy r _ s ((e.order _ a _ v.point).mpr k)
    obtain ⟨x,m,rfl⟩ := (h _).mp i
    exact ⟨x,m,(e.order _ a _ (u.points _ m)).mp j⟩
  rintro ⟨_,t⟩
  refine ⟨e.points _ a,?_⟩
  intro Y hy u y v k
  obtain ⟨z,b,rfl⟩ := e.onto _ v.point
  obtain ⟨X,hx,h⟩ := e.inverse _ hy u.points
  obtain ⟨r,s⟩ := e.pull b u v h
  obtain ⟨x,m,n⟩ := t _ hx r _ s ((e.order _ a _ b).mp k)
  obtain ⟨c,d⟩ := (h _).mp m
  exact ⟨_,d,(e.order _ a _ c).mpr n⟩

theorem point (a : P p) : Point M Q r' (f p) ↔ Point M P l p := by
  constructor
  · rintro ⟨k,y,b,t,u,c⟩
    obtain ⟨x,h,rfl⟩ := e.onto _ b.1
    refine ⟨(e.compact a).mp k,x,(e.compact h).mp b,(e.order _ a _ h).mp t,
      fun v => u ((e.order _ h _ a).mpr v),?_⟩
    intro z w s v
    exact (e.order _ h _ w.1).mp (c _ ((e.compact w.1).mpr w) ((e.order _ a _ w.1).mpr s)
      (fun i => v ((e.order _ w.1 _ a).mp i)))
  rintro ⟨k,x,b,t,u,c⟩
  refine ⟨(e.compact a).mpr k,f x,(e.compact b.1).mpr b,(e.order _ a _ b.1).mpr t,
    fun v => u ((e.order _ b.1 _ a).mp v),?_⟩
  intro y w s v
  obtain ⟨z,h,rfl⟩ := e.onto _ w.1
  exact (e.order _ b.1 _ h).mpr (c _ ((e.compact h).mp w) ((e.order _ a _ h).mp s)
    (fun i => v ((e.order _ h _ a).mpr i)))

end Transport
end
end CanonicalContinuum.Rebuild
