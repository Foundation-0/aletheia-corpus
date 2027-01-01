import Continuum.Automorphism
namespace CanonicalContinuum.Collapse
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Collapse UniversalDet.Limit.Packing
open CanonicalContinuum.Definition CanonicalContinuum.Matrix
noncomputable section
variable {B M V P R G D I X Y H L F W A S T K p q r x y z i j a b : Z}
variable {ι δ α κ : UniversalDet.Ord}
local notation "L₁" => ι.toZFSet
local notation "D₁" => δ.toZFSet

local notation "P₀" => conditions B L₁ D₁
local notation "R₀" => reverse P₀

theorem common (hp : p ∈ P₀) (hq : q ∈ P₀) :
    ∃ a ∈ L₁, BoundedAt L₁ D₁ p a ∧ BoundedAt L₁ D₁ q a := by
  obtain ⟨a,h,b⟩ := (mem.mp hp).2.2
  obtain ⟨z,k,t⟩ := (mem.mp hq).2.2
  rcases ((isOrdinal_toZFSet ι).mem h).subset_total ((isOrdinal_toZFSet ι).mem k) with u|u
  · exact ⟨_,k,fun _ i _ j v => u (b _ i _ j v),t⟩
  exact ⟨_,h,b,fun _ i _ j v => u (t _ i _ j v)⟩

theorem unite (m : ModelsZF B) (hp : p ∈ P₀) (hq : q ∈ P₀)
    (dis : ∀ i x y, pair i x ∈ p → pair i y ∈ q → False) : p ∪ q ∈ P₀ := by
  obtain ⟨a,h,u,v⟩ := common hp hq
  obtain ⟨⟨b,c⟩,r,_⟩ := mem.mp hp
  obtain ⟨⟨e,f⟩,w,_⟩ := mem.mp hq
  refine mem.mpr ⟨⟨fun _ j => (mem_union.mp j).elim (fun k => b k) (fun k => e k),
    m.un c f⟩,?_,_,h,?_⟩
  · intro i x y j k
    rcases mem_union.mp j with s|s <;> rcases mem_union.mp k with t|t
    · exact r s t
    · exact (dis _ _ _ s t).elim
    · exact (dis _ _ _ t s).elim
    exact w s t
  intro i hi y hy k
  exact (mem_union.mp k).elim (u i hi y hy) (v i hi y hy)

namespace Context
variable (c : Context B ι δ)
include c
theorem homogeneous : RelativeHomogeneous B P₀ R₀ {∅} := by
  intro p hp q hq _
  obtain ⟨a,h,u,v⟩ := common hp hq
  obtain ⟨S,s,l⟩ := exchange_away c.model c.regular h
  have r := c.mapped s hp
  have j : shift L₁ D₁ S p ∪ q ∈ P₀ := by
    apply unite c.model.1 r hq
    intro i x y w z
    obtain ⟨⟨_,b⟩,k,m,d,g⟩ := shift_iff.mp w
    have e := pair_mem_prod.mp ((mem.mp hq).1.1 z)
    exact l _ (u _ m _ b g) _ d (v _ e.1 _ e.2 z)
  exact ⟨_,c.shift_graph s,c.permutes s,_,r,pair_graphOn.mpr ⟨hp,rfl⟩,_,j,
    reverse_mem.mpr ⟨j,hq,fun _ z => mem_union.mpr (.inr z)⟩,
    reverse_mem.mpr ⟨j,r,fun _ z => mem_union.mpr (.inl z)⟩⟩

theorem first (n : (B : Set Z).Countable) (g : Generic B P₀ R₀ G) : First B P₀ R₀ ∅ G :=
  ⟨c.model,n,c.base.order,c.greatest,c.closed,c.homogeneous,g,c.od,reverse_def c.model.1 c.od,
    od_iff.mpr (Def.empty c.model.1)⟩

theorem start (n : (B : Set Z).Countable) : ∃ G, First B P₀ R₀ ∅ G := by
  obtain ⟨G,g,_⟩ := c.base.through n c.greatest.1
  exact ⟨_,c.first n g⟩

end Context
end
end CanonicalContinuum.Collapse
