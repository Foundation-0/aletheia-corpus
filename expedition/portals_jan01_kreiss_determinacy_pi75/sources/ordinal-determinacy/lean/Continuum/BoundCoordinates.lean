import Continuum.ThinWitness
namespace CanonicalContinuum.Reflection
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
open CanonicalContinuum.Seeds
variable {s : OrdinaryTower M δ} {e G H p q r u v z a b c L₁ J : Z}
local notation "Θ" => β.toZFSet
local notation "V₁" => extension M G
open UniversalDet.Search.Code.Collapse
open CanonicalContinuum.Intermediate
local notation "C₀" => prod P Q
local notation "S₀" => pairOrder P R Q C₀
local notation "π₁" => Validation.first
local notation "π₂" => Coding.second
local notation "G₁" => project P R H π₁
local notation "G₂" => project Q (reverse Q) H π₂
local notation "Q₀" => Collapse.conditions M Λ Θ
local notation "C₁" => prod P Q₀
local notation "S₁" => pairOrder P R Q₀ C₁
local notation "H₁" => project Q₀ (reverse Q₀) H π₂
local notation "K₁" => CountableIn M Θ
local notation "proj₁" => Tower.values H P (graphOn C₀ π₁)
local notation "proj₂" => Tower.values H Q (graphOn C₀ π₂)

theorem left_iff (s : H ⊆ C₀) :
    p ∈ proj₁ ↔ ∃ q, pair p q ∈ H := by
  constructor
  · intro h
    obtain ⟨_,x,u,v⟩ := mem_sep.mp h
    obtain ⟨a,_,b,_,rfl⟩ := mem_prod.mp (s u)
    have z := (pair_graphOn.mp v).2.trans (Validation.first_pair _ _)
    exact ⟨_,z.symm ▸ u⟩
  rintro ⟨q,h⟩
  exact mem_sep.mpr ⟨(pair_mem_prod.mp (s h)).1,_,h,pair_graphOn.mpr
    ⟨s h,(Validation.first_pair _ _).symm⟩⟩

theorem right_iff (s : H ⊆ C₀) :
    q ∈ proj₂ ↔ ∃ p, pair p q ∈ H := by
  constructor
  · intro h
    obtain ⟨_,x,u,v⟩ := mem_sep.mp h
    obtain ⟨a,_,b,_,rfl⟩ := mem_prod.mp (s u)
    have z := (pair_graphOn.mp v).2.trans (Coding.second_pair _ _)
    exact ⟨_,z.symm ▸ u⟩
  rintro ⟨p,h⟩
  exact mem_sep.mpr ⟨(pair_mem_prod.mp (s h)).2,_,h,pair_graphOn.mpr
    ⟨s h,(Coding.second_pair _ _).symm⟩⟩

theorem common_lower (b : Base M P R) (d : Q ∈ M) (n : Next M Ordinal.omega0 α)
    (l : Directed.Bounded M P R α) (h : H ∈ M) (s : H ⊆ C₀) (w : Refines H S₀)
    (u : Lists M Λ H) : ∃ r ∈ P, ∀ x y, pair x y ∈ H → relates R r x := by
  have g := (graphs b d).1
  have m := Tower.values_mem b.model h b.order.conditions g
  have t : Lists M H proj₁ := by
    refine ⟨_,g,?_,fun _ k => (mem_sep.mp k).2⟩
    exact fun {_ _ _} i j => (pair_graphOn.mp i).2.trans (pair_graphOn.mp j).2.symm
  obtain ⟨p,j,k⟩ := l _ m sep_subset (u.chain t b.model n.mem h m) (by
    intro x a y v
    obtain ⟨z,f⟩ := (left_iff s).mp a
    obtain ⟨c,i⟩ := (left_iff s).mp v
    obtain ⟨r,g,e,q⟩ := w _ f _ i
    obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp (s g)
    exact ⟨_,(left_iff s).mpr ⟨_,g⟩,((rectangle_iff b d).mp e).1,((rectangle_iff b d).mp q).1⟩)
  exact ⟨_,j,fun _ _ z => k _ ((left_iff s).mpr ⟨_,z⟩)⟩

theorem union_unique (b : Base M P R) (o : Collapse.Context M α β)
    (s : H ⊆ C₁) (w : Refines H S₁) :
    UniqueValues (⋃₀ (Tower.values H Q₀ (graphOn C₁ π₂))) := by
  intro i x y h k
  obtain ⟨q,l,f⟩ := mem_sUnion.mp h
  obtain ⟨v,t,j⟩ := mem_sUnion.mp k
  obtain ⟨p,a⟩ := (right_iff s).mp l
  obtain ⟨z,c⟩ := (right_iff s).mp t
  obtain ⟨r,n,d,e⟩ := w _ a _ c
  obtain ⟨u,_,q',g,rfl⟩ := mem_prod.mp (s n)
  exact (Collapse.mem.mp g).2.1
    ((reverse_mem.mp ((rectangle_iff b o.od.1).mp d).2).2.2 f)
    ((reverse_mem.mp ((rectangle_iff b o.od.1).mp e).2).2.2 j)

end
end CanonicalContinuum.Reflection
