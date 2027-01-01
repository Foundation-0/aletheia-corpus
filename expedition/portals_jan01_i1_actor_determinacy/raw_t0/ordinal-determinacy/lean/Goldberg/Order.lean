import Goldberg.Choices

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Search.Code.Foundation

def score (D A R x : Z) := pickValue D (fun i => x ∈ A ∧ Label D A R x i)

theorem score_fn (m : ModelsZF D) (a : A ∈ D) (r : R ∈ D) : Fn D (score D A R) := by
  apply Tm.pickValueOf (p := fun v i => v () ∈ A ∧ Label D A R (v ()) i) m
  · unfold Label Labels
    model
  exact fun _ _ _ b _ c f g => Label.unique m f.1 b c f.2 g.2

structure Order (D A R : Z) : Prop where
  model : ModelsZF D
  domain : A ∈ D
  edges : R ∈ D
  smaller : A ⊆ Good D A R
  trans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, pair x y ∈ R → pair y z ∈ R → pair x z ∈ R
  weak : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, pair x y ∉ R → pair y z ∉ R → pair x z ∉ R

namespace Order
variable (o : Order D A R)
include o

theorem mark (h : x ∈ A) : score D A R x ∈ D ∧ Label D A R x (score D A R x) := by
  obtain ⟨b,d,g⟩ := (good_iff.mp (o.smaller h)).2
  have e : score D A R x = b :=
    pickValue_eq (p := fun i => x ∈ A ∧ Label D A R x i)
      (fun _ t _ u f z => Label.unique o.model h t u f.2 z.2) d ⟨h,g⟩
  rw [e]
  exact ⟨d,g⟩

theorem lower (h : x ∈ A) (e : y ∈ A) (r : pair x y ∈ R) :
    score D A R y ∈ score D A R x := by
  obtain ⟨i,l,b⟩ := (o.mark h).2.next h (o.mark h).1 e r
  rw [Label.unique o.model e (o.mark e).1 (o.model.trans _ (o.mark h).1 l) (o.mark e).2 b]
  exact l

theorem prior (h : x ∈ A) (e : i ∈ score D A R x) :
    ∃ y ∈ A, pair x y ∈ R ∧ score D A R y = i := by
  obtain ⟨y,t,u,v⟩ := (o.mark h).2.prev h (o.mark h).1 e
  exact ⟨_,t,u,Label.unique o.model t (o.mark t).1 (o.model.trans _ (o.mark h).1 e) (o.mark t).2 v⟩

theorem le (h : x ∈ A) (e : y ∈ A) (b : pair x y ∉ R) :
    score D A R x ⊆ score D A R y := by
  intro i t
  obtain ⟨z,a,f,rfl⟩ := o.prior h t
  exact o.lower e a (by_contra fun g => o.weak _ h _ e _ a b g f)

theorem exact_lt (h : x ∈ A) (e : y ∈ A) :
    score D A R y ∈ score D A R x ↔ pair x y ∈ R :=
  ⟨fun g => by_contra fun r => mem_irrefl _ (o.le h e r g),o.lower h e⟩

theorem ordinal : (im A (score D A R)).IsOrdinal := by
  apply Listing.ordinal_iff.mp
  intro i d j e
  obtain ⟨x,h,rfl⟩ := im_iff.mp d
  obtain ⟨y,b,f,rfl⟩ := o.prior h e
  refine ⟨im_iff.mpr ⟨_,b,rfl⟩,?_⟩
  intro u s
  obtain ⟨z,a,g,rfl⟩ := o.prior b s
  exact o.lower h a (o.trans _ h _ b _ a f g)

end Order

end
end VerificationMaster.Goldberg
