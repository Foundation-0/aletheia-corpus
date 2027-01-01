import Continuum.OrdinalIndex
namespace CanonicalContinuum.Tag
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Rebuild
noncomputable section
variable {M N V I R X S K J H G F T W B D Y E U A C p q r i j k x y z a b : Z}

variable {e : Z → Z}

def Bit (N X R a i : Z) :=
  ∃ p ∈ X, IndexAt N X R i p ∧ ∃ q ∈ X, lt R a q ∧ LastMark X R p q

def Decoded (N B X R S : Z) :=
  S ⊆ B ∧ ∃ a ∈ X, Row X R a ∧ ∀ i ∈ B, i ∈ S ↔ Bit N X R a i

namespace Copy
variable (c : Copy D Y X R e)
include c

theorem above (v : x ∈ Y) (u : q ∈ X) (l : lt R (e (atom x)) q) :
    ∃ i ∈ D, i ∈ x ∧ q = e (tip x i) := by
  obtain ⟨t,h,rfl⟩ := c.onto _ u
  rcases (c.less (atom_in v) h).mp l with
    ⟨_,_,_,_,z,_⟩|⟨_,_,_,_,_,_,z,_⟩|⟨y,_,j,a,z,rfl⟩
  · exact (atom_mark z).elim
  · exact (atom_mark z).elim
  obtain rfl := atom_eq.mp z
  rcases node_cases h with ⟨_,_,z⟩|⟨_,_,z⟩|⟨_,_,_,_,w,z⟩
  · exact (tip_mark z).elim
  · exact (tip_atom z).elim
  obtain ⟨rfl,rfl⟩ := tip_eq.mp z
  exact ⟨_,a,w,rfl⟩

theorem bit (f : enum D e ∈ N) (v : x ∈ Y) (a : i ∈ D) :
    Bit N X R (e (atom x)) i ↔ i ∈ x := by
  constructor
  · rintro ⟨p,hp,w,q,hq,l,r⟩
    obtain ⟨k,b,z,rfl⟩ := c.above v hq l
    obtain ⟨p,t,rfl⟩ := c.onto _ hp
    obtain ⟨j,d,rfl⟩ := (c.marker_iff t).mp r.1
    rw [c.index_unique (c.ord.mem a) d w,(c.last v b z d).mp r]
    exact z
  intro h
  have t := tip_in v a h
  exact ⟨_,c.maps _ (mark_in a),c.index f a,_,c.maps _ t,(c.less (atom_in v) t).mpr
    (.inr (.inr ⟨x,v,i,a,rfl,rfl⟩)),(c.last v a h a).mpr rfl⟩

theorem recover (f : enum D e ∈ N) (s : B ⊆ D) (u : ∀ x ∈ Y, x ⊆ B) :
    Decoded N B X R S ↔ S ∈ Y := by
  constructor
  · rintro ⟨t,p,h,r,k⟩
    obtain ⟨q,v,rfl⟩ := c.onto _ h
    obtain ⟨x,y,rfl⟩ := (c.row_iff v).mp r
    have eq : S = x := by
      ext i
      by_cases a : i ∈ B
      · exact (k _ a).trans (c.bit f y (s a))
      exact iff_of_false (mt (@t i) a) (mt (@u x y i) a)
    exact eq.symm ▸ y
  intro y
  have t := atom_in (D := D) y
  exact ⟨u _ y,_,c.maps _ t,(c.row_iff t).mpr ⟨_,y,rfl⟩,fun _ a => (c.bit f y (s a)).symm⟩

end Copy
end
end CanonicalContinuum.Tag
