import Continuum.Homogeneous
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

namespace Context
variable (c : Context B ι δ)
include c

theorem above (h : i ∈ L₁) : ∃ j ∈ L₁, i ∈ j :=
  ((Limit.noLast_iff ι).mpr (c.regular.limit c.model.1)).2 _ h

theorem single (h : i ∈ L₁) (v : y ∈ D₁) : ({pair i y} : Z) ∈ P₀ := by
  have m := c.model.1
  obtain ⟨a,k,t⟩ := c.above h
  refine mem.mpr ⟨⟨fun _ b => (mem_singleton.mp b).symm ▸ pair_mem_prod.mpr ⟨h,v⟩,
    m.sing (m.ordered (m.trans _ c.row h) (m.trans _ c.target v))⟩,?_,_,k,?_⟩
  · intro j x z w q
    exact (pair_inj.mp ((mem_singleton.mp w).trans (mem_singleton.mp q).symm)).2
  intro j _ z _ r
  exact (pair_inj.mp (mem_singleton.mp r)).1.symm ▸ t

theorem add (a : p ∈ P₀) (h : i ∈ L₁) (v : y ∈ D₁) (free : ∀ z, pair i z ∉ p) :
    ∃ q ∈ P₀, pair i y ∈ q ∧ relates R₀ q p := by
  have z := c.single h v
  have u : ({pair i y} : Z) ∪ p ∈ P₀ := by
    apply unite c.model.1 z a
    intro j x b s r
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (mem_singleton.mp s)
    exact free _ r
  exact ⟨_,u,mem_union.mpr (.inl (mem_singleton.mpr rfl)),
    reverse_mem.mpr ⟨u,a,fun _ k => mem_union.mpr (.inr k)⟩⟩

theorem hits (g : Generic B P₀ R₀ G) (v : y ∈ D₁) : ∃ i ∈ L₁, pair i y ∈ ⋃₀ G := by
  have m := c.model.1
  let U := (P₀).sep fun p => ∃ i ∈ L₁, pair i y ∈ p
  have e : Expressible (fun _ (w : Option (Fin 2) → Z) =>
    ∃ i ∈ w (some 0), pair i (w (some 1)) ∈ w none) := by firstOrder
  have k : U ∈ B := e.sep m c.od.1 ![L₁,y] (by
    intro i; fin_cases i; exact c.row; exact m.trans _ c.target v)
  have d (p) (b : p ∈ G) : ∃ q ∈ U, relates R₀ q p := by
    have a := g.cond _ b
    obtain ⟨i,h,t⟩ := (mem.mp a).2.2
    have f (z) (j : pair i z ∈ p) : False :=
      mem_irrefl _ (t _ h _ (pair_mem_prod.mp ((mem.mp a).1.1 j)).2 j)
    obtain ⟨q,w,r,s⟩ := c.add a h v f
    exact ⟨_,mem_sep.mpr ⟨w,_,h,r⟩,s⟩
  obtain ⟨p,b,a⟩ := c.base.meet g k d
  obtain ⟨_,i,h,t⟩ := mem_sep.mp a
  exact ⟨_,h,mem_sUnion_of_mem t b⟩

theorem domain (g : Generic B P₀ R₀ G) (h : i ∈ L₁) : ∃ y ∈ D₁, pair i y ∈ ⋃₀ G := by
  have m := c.model.1
  let U := (P₀).sep fun p => ∃ y ∈ D₁, pair i y ∈ p
  have e : Expressible (fun _ (w : Option (Fin 2) → Z) =>
    ∃ y ∈ w (some 0), pair (w (some 1)) y ∈ w none) := by firstOrder
  have k : U ∈ B := e.sep m c.od.1 ![D₁,i] (by
    intro j; fin_cases j; exact c.target; exact m.trans _ c.row h)
  have d (p) (b : p ∈ G) : ∃ q ∈ U, relates R₀ q p := by
    have a := g.cond _ b
    by_cases r : ∃ z, pair i z ∈ p
    · obtain ⟨z,w⟩ := r
      exact ⟨_,mem_sep.mpr ⟨a,_,(pair_mem_prod.mp ((mem.mp a).1.1 w)).2,w⟩,c.base.reflexive a⟩
    have v := Ordinal.toZFSet_mem_toZFSet_iff.mpr c.positive
    obtain ⟨q,w,u,s⟩ := c.add a h v (fun _ j => r ⟨_,j⟩)
    exact ⟨_,mem_sep.mpr ⟨w,_,v,u⟩,s⟩
  obtain ⟨p,b,a⟩ := c.base.meet g k d
  obtain ⟨_,y,v,t⟩ := mem_sep.mp a
  exact ⟨_,v,mem_sUnion_of_mem t b⟩

theorem union_generic (g : Generic B P₀ R₀ G) :
    ⋃₀ G ∈ extension B G ∧ Approx.Surjects L₁ D₁ (⋃₀ G) := by
  refine ⟨(c.base.zf g).union _ (c.base.generic_mem g),isFunc_iff.mpr ⟨?_,?_,
    fun _ h => c.domain g h⟩,fun _ v => c.hits g v⟩
  · intro z h
    obtain ⟨p,a,r⟩ := mem_sUnion.mp h
    exact (mem.mp (g.cond _ a)).1.1 r
  intro i x y a b
  obtain ⟨p,hp,k⟩ := mem_sUnion.mp a
  obtain ⟨q,hq,l⟩ := mem_sUnion.mp b
  obtain ⟨r,v,u,w⟩ := g.directed _ hp _ hq
  exact (mem.mp (g.cond _ v)).2.1 ((reverse_mem.mp u).2.2 k) ((reverse_mem.mp w).2.2 l)

end Context
end
end CanonicalContinuum.Collapse
