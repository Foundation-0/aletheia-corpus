import Coding.Selection
import UniversalDet.DefOperations

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000

open OrdinalDefinition Propagation Search.Code.Listing
variable {ι : Type}

def MaxSet (a b d : Z) :=
  (∀ x ∈ d, x ∈ a ∨ x ∈ b) ∧ (∀ x ∈ a, x ∈ d) ∧ ∀ y ∈ b, y ∈ d

theorem maximum : MaxSet a b z ↔ z = a ∪ b := by
  constructor
  · intro t
    ext x
    exact Iff.trans ⟨t.1 x,fun l => l.elim (t.2.1 x) (t.2.2 x)⟩ mem_union.symm
  rintro rfl
  exact ⟨fun _ h => mem_union.mp h,fun _ h => mem_union.mpr (.inl h),
    fun _ h => mem_union.mpr (.inr h)⟩

def Minimum (K A y : Z) :=
  ∃ u ∈ K, ∃ v ∈ K, ∃ p ∈ K, y = pair u v ∧ MaxSet u v p ∧
    ∀ a ∈ K, ∀ b ∈ K, ∀ d ∈ K, pair a b ∈ A → MaxSet a b d →
      d ∉ p ∧ (d = p → a ∉ u ∧ (a = u → b ∉ v))

theorem minimum_iff (o : K.IsOrdinal) (sub : A ⊆ prod K K) (e : y ∈ A) :
    Minimum K A y ↔ LeastPair A y := by
  constructor
  · rintro ⟨u,_,v,_,p,_,rfl,l,t⟩
    obtain rfl := maximum.mp l
    refine ⟨e,?_⟩
    intro x a
    have q := level_mem o (sub a)
    obtain ⟨j,h,k,d,rfl⟩ := mem_prod.mp (sub a)
    simp only [Propagation.level,left_pair,right_pair] at q ⊢
    exact t j h k d _ q a (maximum.mpr rfl)
  rintro ⟨_,t⟩
  have q := level_mem o (sub e)
  obtain ⟨j,h,k,d,rfl⟩ := mem_prod.mp (sub e)
  simp only [Propagation.level,left_pair,right_pair] at q
  refine ⟨_,h,_,d,_,q,rfl,maximum.mpr rfl,?_⟩
  intro u _ v _ l _ p b
  obtain rfl := maximum.mp b
  simpa only [Propagation.level,left_pair,right_pair] using t _ p

/-- An order index given by a partial enumeration in the model. It is
upward absolute for models related by inclusion. -/
def Place (D K X i z : Z) :=
  ∃ a ∈ D, ∃ F ∈ D, OrdinalTest a ∧ IsFunc a X F ∧
    (∀ j ∈ a, ∃ A ∈ D, Listing.Unused X j F A ∧ ∃ y ∈ A, pair j y ∈ F ∧ Minimum K A y) ∧
    i ∈ a ∧ pair i z ∈ F

theorem Place.lift (e : Place H K X i z) (s : H ⊆ D) : Place D K X i z := by
  obtain ⟨a,h,F,k,p,f,t,r⟩ := e
  refine ⟨_,s h,_,s k,p,f,?_,r⟩
  intro j l
  obtain ⟨A,b,r⟩ := t j l
  exact ⟨_,s b,r⟩

theorem place_iff (o : K.IsOrdinal) (w : Selection D (prod K K))
    (p : ∀ A z, pair A z ∈ w.graph → LeastPair A z) :
    Place D K (prod K K) i z ↔ Listing.Index D (prod K K) w.graph i z := by
  constructor
  · rintro ⟨a,h,F,k,q,f,t,u,v⟩
    refine ⟨_,h,_,k,⟨q,f,?_⟩,u,v⟩
    intro j l
    obtain ⟨A,b,r,y,e,g,d⟩ := t j l
    have s : A ⊆ prod K K := fun _ a => r.1 _ a
    obtain ⟨x,_,i',_⟩ := w.picks _ b s ⟨_,e⟩
    obtain rfl := least_pair_eq o s (p _ _ i') ((minimum_iff o s e).mp d)
    exact ⟨_,b,r,_,e,i',g⟩
  rintro ⟨a,h,F,k,⟨q,f,t⟩,u,v⟩
  refine ⟨_,h,_,k,q,f,?_,u,v⟩
  intro j l
  obtain ⟨A,b,r,y,e,g,d⟩ := t j l
  exact ⟨_,b,r,_,e,d,(minimum_iff o (fun _ a => r.1 _ a) e).mpr (p _ _ g)⟩

def PairDomain (K X : Z) :=
  (∀ z ∈ X, ∃ i ∈ K, ∃ j ∈ K, z = pair i j) ∧ (∀ i ∈ K, ∀ j ∈ K, pair i j ∈ X)

theorem pair_domain : PairDomain K X ↔ X = prod K K := by
  constructor
  · intro t
    ext z
    refine ⟨fun e => mem_prod.mpr (t.1 _ e),?_⟩
    intro e
    obtain ⟨i,p,j,q,rfl⟩ := mem_prod.mp e
    exact t.2 i p j q
  rintro rfl
  exact ⟨fun _ e => mem_prod.mp e,fun _ p _ q => pair_mem_prod.mpr ⟨p,q⟩⟩

def pairOp : Operation := fun D K _ _ _ P =>
  ∃ X ∈ D, PairDomain K X ∧ IsFunc X K P ∧
    ∀ z ∈ X, ∀ i ∈ K, pair z i ∈ P → Place D K X i z

theorem place_code (k a j x : ι) :
    Expressible (fun W v => Place W (v k) (v a) (v j) (v x)) := by
  unfold Place OrdinalTest Listing.Unused Minimum MaxSet
  firstOrder

theorem pair_code : OrdinalDefinition.Code pairOp := by
  intro ι k a b c p
  unfold pairOp PairDomain
  firstOrder

end
end VerificationMaster.Coding
