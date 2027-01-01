import Continuum.RealizeQuery
namespace CanonicalContinuum.Width
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {Φ : Query}

theorem partial_thin (m : ModelsZF M) (k : I ∈ M) (n : I.Nonempty)
    (a' : A ∈ M) (b' : B ∈ M) (u : B.Nonempty) (x' : X ∈ M)
    (s' : X ⊆ prod A B) (f' : UniqueValues X) :
    X ∈ Thin M I A B := by
  refine (thin_iff m k a' b' u).mpr ⟨⟨s',x'⟩,?_⟩
  intro a i
  obtain ⟨j,t⟩ := n
  let R := prod I (slot B X a)
  refine ⟨R,m.product k (slot_mem m b' x' (m.trans _ a' i)),?_,?_⟩
  · exact fun {_ _ _} p q => f' (mem_sep.mp (pair_mem_prod.mp p).2).2
      (mem_sep.mp (pair_mem_prod.mp q).2).2
  exact fun _ h => ⟨j,t,pair_mem_prod.mpr ⟨t,h⟩⟩

theorem Full.thin (f : Full M V) (k : I ∈ M) (a' : A ∈ M) (b' : B ∈ M) :
    Thin M I A B = Thin V I A B := by
  ext x
  constructor
  · exact thin_up f.sub
  intro h
  obtain ⟨i,r⟩ := mem_sep.mp h
  refine mem_sep.mpr ⟨(f.power (f.base.product a' b')).symm ▸ i,?_⟩
  intro a u
  obtain ⟨g,v,t⟩ := r _ u
  exact ⟨g,f.graph k b' v t.1,t⟩

theorem Minor.uniform (m : Minor M V κ) : UniformCover M V κ := by
  obtain ⟨_,_,_,_,o,g,rfl,t⟩ := m
  exact uniform_cover o g t

/-- Each ground sees a bound on the original, possibly larger, width.
The small common enlargement is applied only to a partial function. -/
theorem broader (v : ModelsZFC V) (l : Omega.Big V κ)
    (m : Minor M V κ) (r : Minor N V κ) (a : A ∈ M) (b : B ∈ M)
    (u : A ∈ N) (w : B ∈ N) (n : B.Nonempty)
    (k : η.toZFSet ∈ M) (i' : κ ≤ η) (x' : X ∈ Thin M η.toZFSet A B) :
    ∃ H ∈ Thin M η.toZFSet A B, X ⊆ H ∧ H ∈ N := by
  have z := m.ground
  have k' := z.ordinal l.card.1
  have kj := r.ground.ordinal (z.sub k)
  obtain ⟨F,h,s',f',c⟩ := lay m.1 a k b x'
  have p := partial_thin v.1 l.card.1 ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l.uncountable⟩
    (z.sub (m.1.1.product a k)) (z.sub b) n (z.sub h) s' f'
  obtain ⟨Y,j,q,o,t⟩ := two v l m r (m.1.1.product a k) b (r.1.1.product u kj) w n p
  obtain ⟨Z,i,y⟩ := expand m.1 v z.sub m.uniform (m.1.1.product a k) k' b l.uncountable.le n j
  have rows := ((thin_iff m.1.1 k' (m.1.1.product a k) b n).mp i).2
  refine ⟨_,flat_thin m.1 a k b (l.uncountable.le.trans i') n o ?_,?_,flatten_mem r.1.1 u kj w t⟩
  · intro x d
    apply (rows _ d).adjust (sub i')
    exact fun _ e => mem_sep.mpr ⟨(mem_sep.mp e).1,y (mem_sep.mp e).2⟩
  intro z p'
  have d := (in_space.mp (mem_sep.mp x').1).1 p'
  obtain ⟨a,e,x,g,rfl⟩ := mem_prod.mp d
  obtain ⟨j,l',q'⟩ := c _ _ p'
  exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨e,g⟩,j,l',q q'⟩
end
end CanonicalContinuum.Width
