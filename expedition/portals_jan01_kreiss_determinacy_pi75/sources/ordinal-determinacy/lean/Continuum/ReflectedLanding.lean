import Continuum.Landing
namespace CanonicalContinuum.Seeds
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
variable {s : OrdinaryTower M δ}
local notation "F₀" => Long.lists M Λ E
local notation "C₀" => trace M Λ
variable {e Z₀ : Z}
local notation "Θ" => β.toZFSet
namespace Point
variable (p : Point M α δ s)
include p

theorem landing (x : X ∈ M) (rank : X.rank < δ) (l : Λ ⊆ X) (i : I ∈ M)
    (a : e ∈ M) (f : Onto I X e) (h : A ∈ M) (t : Meets M X A) :
    Occurs s Landing ![CountableIn M X,X,e,A,Λ] I := by
  have m := p.model.1
  obtain ⟨k,w⟩ := (stationary_seed p.model p.limit s x rank h).mp t
  let j := s.images k
  refine ⟨k,_,s.domain X x rank k,range_image m j i x a f,w,?_⟩
  intro u hu b
  obtain ⟨v,rfl⟩ := mem_range.mp hu
  have q := (j.elem.mem (m.trans _ i v.property) p.first.mem).mpr b
  exact mem_range.mpr ⟨⟨v.val,l q⟩,rfl⟩

theorem landed (x : X ∈ M) (rank : X.rank < δ) (h : A ∈ M)
    (d : D ∈ M) (l : Λ ⊆ D) (y : Y ∈ M) (z : Y ⊆ X)
    (r : ∀ j : Image M, RangeTest (j.map X) (j.map e) (imageSupport j.map D) (imageSupport j.map Y))
    (t : Occurs s Landing ![CountableIn M X,X,e,A,Λ] D) :
    Λ ⊆ Y ∧ Meets M Y A := by
  obtain ⟨k,u,w,b,i,c⟩ := t
  let j := s.images k
  have g := sample_sub p.model.1 j x w
  have v : imageSupport j.map Y ⊆ j.map X := by
    intro a ha
    obtain ⟨p₀,rfl⟩ := mem_range.mp ha
    exact (j.elem.mem (p.model.1.trans _ y p₀.property) x).mp (z p₀.property)
  have eq : u = imageSupport j.map Y := by
    ext a
    exact ⟨fun q => (r j a (g q)).mpr ((b a (g q)).mp q),
      fun q => (b a (v q)).mpr ((r j a (v q)).mp q)⟩
  subst u
  refine ⟨?_,(stationary_seed p.model p.limit s y ((rank_mono z).trans_lt rank) h).mpr ⟨k,i⟩⟩
  intro a ha
  have ma := p.model.1.trans _ d (l ha)
  have sa : j.map a ∈ imageSupport j.map D := mem_range.mpr ⟨⟨a,l ha⟩,rfl⟩
  have ta : j.map a ∈ imageSupport j.map Y :=
    c _ sa ((j.elem.mem ma p.first.mem).mp ha)
  obtain ⟨o,ho⟩ := mem_range.mp ta
  apply (j.elem.mem ma y).mpr
  rw [← show j.map o.val = j.map a from ho]
  exact (j.elem.mem (p.model.1.trans _ y o.property) y).mp o.property

end Point
end
end CanonicalContinuum.Seeds
