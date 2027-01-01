import Continuum.Listing
namespace CanonicalContinuum.Cone
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R X S K J H G F T W B D Y E U A C L V p q r i j k x y z a b : Z}
variable {f : Z → Z}
namespace Listing
variable (d : Listing M K C f)
include d

theorem mem (a : i ∈ K) : f i ∈ K := d.club.1 _ (d.maps _ a)

theorem lt (a : i ∈ K) (b : j ∈ K) : f i ∈ f j ↔ i ∈ j := by
  refine ⟨fun h => ?_,d.inc _ a _ b⟩
  rcases (d.ord.mem a).mem_trichotomous (d.ord.mem b) with k|rfl|k
  · exact k
  · exact (mem_irrefl _ h).elim
  exact (mem_asymm h (d.inc _ b _ a k)).elim

theorem inj (a : i ∈ K) (b : j ∈ K) (h : f i = f j) : i = j := by
  rcases (d.ord.mem a).mem_trichotomous (d.ord.mem b) with k|k|k
  · have w := d.inc _ a _ b k
    rw [h] at w
    exact (mem_irrefl _ w).elim
  · exact k
  have w := d.inc _ b _ a k
  rw [h] at w
  exact (mem_irrefl _ w).elim

theorem dom_le (a : i ∈ K) : i ⊆ f i := dominates d.ord (fun _ h => d.mem h) d.inc a

/-- A putative gap gives a least strict bound for the earlier values
below f(i). Closure puts the bound in the range, a contradiction. -/
theorem continuous (h : i ∈ K) (l : Limit.NoLast i) (a : x ∈ f i) :
    ∃ j ∈ i, x ∈ f j := by
  have o := d.ord.mem (d.mem h)
  have sub := d.ord.isTransitive _ h
  have step (j) (b : j ∈ i) := d.inc _ (sub b) _ h b
  by_contra n
  let S : Set Z := {z | z ∈ f i ∧ ∀ j ∈ i, f j ∈ z}
  have s : x ∈ S := by
    refine ⟨a,?_⟩
    intro j b
    obtain ⟨k,c,p⟩ := l.2 _ b
    have t := d.inc _ (sub b) _ (sub c) p
    rcases (o.mem (step _ c)).mem_trichotomous (o.mem a) with w|w|w
    · exact (o.mem a).isTransitive _ w t
    · exact w ▸ t
    exact (n ⟨_,c,w⟩).elim
  obtain ⟨z,⟨v,w⟩,u⟩ := ZFSet.mem_wf.has_min S ⟨x,s⟩
  have p : Omega.Unbounded z C := by
    intro y hy
    by_contra r
    apply u y ⟨o.isTransitive _ v hy,?_⟩ hy
    intro j b
    obtain ⟨k,c,q⟩ := l.2 _ b
    have t := d.inc _ (sub b) _ (sub c) q
    rcases ((o.mem v).mem (w _ c)).mem_trichotomous ((o.mem v).mem hy) with g|g|g
    · exact ((o.mem v).mem hy).isTransitive _ g t
    · exact g ▸ t
    exact (r ⟨_,w _ c,g,d.maps _ (sub c)⟩).elim
  obtain ⟨j,b,_⟩ := l.1
  have q : Limit.NoLast z := ⟨⟨_,w _ b,rfl⟩,fun y hy => by
    obtain ⟨k,c,t,_⟩ := p _ hy
    exact ⟨_,c,t⟩⟩
  have c := d.club.2.2 _ (d.ord.isTransitive _ (d.mem h) v) q p
  obtain ⟨k,g,rfl⟩ := d.onto _ c
  exact mem_irrefl _ (w _ ((d.lt g h).mp v))

end Listing
end
end CanonicalContinuum.Cone
