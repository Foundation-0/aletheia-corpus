import Continuum.MatchingSeed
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
variable {q : Cross.Supported M δ} {e r : Z}
local notation "X₀" => q.f.support
local notation "U₀" => CountableIn M X₀
local notation "h₀" => q.f.graph
namespace Point
variable (p : Point M α δ s)
include p

theorem agree (ref : Reflects M Λ) (her : Cross.AllHereditary s)
    (y : E ∈ M) (h : Fixed s E) (d : Bool) (a : g ∈ F₀) (b : f ∈ F₀)
    (k : s.Index) (l : compares d (score s Λ g k) (score s Λ f k)) :
    ∃ u ∈ F₀, Constant (score s Λ) u ∧ ∃ i,
      score s Λ u i = score s Λ g i ∧ compares d (score s Λ g i) (score s Λ f i) := by
  obtain ⟨q,_,w,t⟩ := her _ (p.old y a k)
  let X := q.f.support ∪ Λ
  have x := p.model.1.un q.f.inside p.first.mem
  have be : Λ ⊆ X := fun _ z => mem_union.mpr (.inr z)
  have lt : X.rank < δ := by unfold X; rw [rank_union]; exact max_lt q.f.small p.height
  have eq : X ∩ q.f.support = q.f.support := ZFSet.ext fun _ =>
    ⟨fun z => (mem_inter.mp z).2,fun z => mem_inter.mpr ⟨mem_union.mpr (.inl z),z⟩⟩
  let v := ![q.f.support,CountableIn M q.f.support,q.f.graph,Λ,E,g,f]
  have hv : InModel M v := by
    intro i; fin_cases i
    · exact q.f.inside
    · exact countable_in p.model.1 q.f.inside
    · exact q.vis
    · exact p.first.mem
    · exact y
    · exact (Long.lists_iff.mp a).1
    exact (Long.lists_iff.mp b).1
  have c : Occurs s (Match d) v X := by
    refine ⟨k,(p.matched (q := q) d y a b x be k).mpr ⟨l,?_⟩⟩
    change pair (imageSupport _ (X ∩ q.f.support)) _ ∈ _
    rw [eq]
    exact w k
  obtain ⟨D,u,j,_,en,⟨i,z⟩,_⟩ :=
    p.reflect ref x be lt (match_code d) hv c (match_code d) hv c
  obtain ⟨r,entry⟩ := (p.matched (q := q) d y a b u j i).mp z
  have non : (E : Z).Nonempty := by
    have fn := (Long.lists_iff.mp a).2
    have we := p.first.above p.model.1 p.model.1.omega_mem
    obtain ⟨t,r,_⟩ := fn.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr we)
    exact ⟨_,(pair_mem_prod.mp (fn.1 r)).2⟩
  obtain ⟨v₀,m,n,o⟩ := p.smaller y non h u en t i (p.bound y a i) entry
  refine ⟨v₀,m,n,i,Ordinal.toZFSet_injective ?_,r⟩
  exact isFunc_unique (lift p.model.1 (s.images i) (countable_in p.model.1 q.f.inside)
    q.hy q.vis q.f.fn) (o i) entry

theorem scores (cnt : (M : Set Z).Countable) (ref : Reflects M Λ) (her : Cross.AllHereditary s)
    (y : E ∈ M) (h : Fixed s E) :
    Scores F₀ (table true F₀ E C₀) (table false F₀ E C₀) (score s Λ) := by
  have n := s.system.some_index cnt
  refine ⟨n,fun _ a _ b => p.comparison true y a b,
    fun _ a _ b => p.comparison false y a b,?_,?_⟩
  · intro g a
    obtain ⟨k⟩ := n
    obtain ⟨u,v,c,i,t,_⟩ := p.agree ref her y h false a a k (le_refl _)
    exact ⟨u,v,c,i,t⟩
  rintro f b _ g a ⟨k,l⟩
  exact p.agree ref her y h true a b k l

end Point
end
end CanonicalContinuum.Seeds
