import Continuum.BoundCoordinates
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
local notation "Z₀" => Tower.values H Q₀ (graphOn C₁ π₂)
local notation "E₀" => ⋃₀ Z₀
local notation "D₀" => Tower.values Λ Θ E₀
local notation "A₀" => readBits K₁ G T
local notation "N₀" => mark Λ Θ K₁ P Q₀ T
local notation "B₀" => demands Λ Θ P Q₀

theorem collapse_map (b : Base M P R) (o : Collapse.Context M α β)
    (h : H ∈ M) (s : H ⊆ C₁) (w : Refines H S₁) (r : HitAll Λ H B₀) :
    E₀ ∈ M ∧ D₀ ∈ M ∧ D₀ ⊆ Θ ∧ Λ ⊆ D₀ ∧ Onto Λ D₀ E₀ := by
  have m := b.model
  have u := m.union _ (Tower.values_mem m h o.od.1 (graphs b o.od.1).2)
  have t (i) (l : i ∈ Λ) : TotalAt i Θ E₀ ∧ i ∈ D₀ := by
    obtain ⟨z,j,k⟩ := r i l
    obtain ⟨p,_,q,_,rfl⟩ := mem_prod.mp (s j)
    obtain ⟨_,_,_,d,a,v,y⟩ := demand_iff.mp k
    have c : q ⊆ E₀ := fun _ a => mem_sUnion_of_mem a ((right_iff s).mpr ⟨_,j⟩)
    refine ⟨?_,mem_sep.mpr ⟨(pair_mem_prod.mp ((Collapse.mem.mp (pair_mem_prod.mp (s j)).2).1.1 y)).2,
      a,v,c y⟩⟩
    intro x g
    obtain ⟨b,p,l⟩ := d _ g
    exact ⟨_,p,c l⟩
  refine ⟨u,Tower.values_mem m o.row o.target u,sep_subset,fun _ l => (t _ l).2,
    isFunc_iff.mpr ⟨?_,union_unique b o s w,?_⟩,fun _ k => (mem_sep.mp k).2⟩
  · intro z hz
    obtain ⟨q,i,p⟩ := mem_sUnion.mp hz
    obtain ⟨x,hi,y,j,rfl⟩ := mem_prod.mp ((Collapse.mem.mp (mem_sep.mp i).1).1.1 p)
    exact pair_mem_prod.mpr ⟨hi,mem_sep.mpr ⟨j,x,hi,hz⟩⟩
  intro i l
  obtain ⟨a,k,v⟩ := o.above l
  obtain ⟨b,j,p⟩ := (t _ k).1 i v
  exact ⟨_,mem_sep.mpr ⟨j,i,l,p⟩,p⟩

theorem below (b : Base M P R) (o : Collapse.Context M α β) (s : H ⊆ C₁)
    (w : Refines H S₁) (l : ∀ x y, pair x y ∈ H → relates R r x)
    (g : Forcing.Generic M P R G) (k : r ∈ G) :
    ∀ i ∈ readBits Λ H N₀, ∃ a ∈ A₀, RangeTest Θ E₀ i a := by
  intro i h
  obtain ⟨_,z,v,y⟩ := mem_sep.mp h
  obtain ⟨p,j,q,_,rfl⟩ := mem_prod.mp (s v)
  obtain ⟨_,_,_,u,a,x,e,t⟩ := mark_iff.mp y
  have m : q ⊆ E₀ := fun _ a => mem_sUnion_of_mem a ((right_iff s).mpr ⟨_,v⟩)
  exact ⟨_,mem_sep.mpr ⟨x,p,g.upward _ k _ j (l p q v),e⟩,
    (expands u m (union_unique b o s w)).mp t⟩

end
end CanonicalContinuum.Reflection
