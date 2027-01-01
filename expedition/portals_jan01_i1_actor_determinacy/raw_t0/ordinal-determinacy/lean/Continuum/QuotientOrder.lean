import Continuum.GroundFactor
namespace CanonicalContinuum.Intermediate
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {π : Z → Z}
local notation "N₁" => extension M H
local notation "V₁" => extension M G
local notation "P₁" => readBits P H (graphOn P π)
def restricted (R P : Z) := R ∩ prod P P
local notation "R₁" => restricted R P₁

/-- The generic in the smaller forcing is fixed. Lifting to an extension
of its condition suffices, so no exactness is needed here. -/
structure QuotientData (M P R G Q S H : Z) (π : Z → Z) : Prop where
  source : Base M P R
  target : Base M Q S
  full : Generic M P R G
  part : Generic M Q S H
  inside : H ∈ extension M G
  graph : graphOn P π ∈ M
  image : ∀ p ∈ G, π p ∈ H
  lift : ∀ p ∈ P, ∀ q, relates S q (π p) → ∃ r, relates R r p ∧ relates S (π r) q

theorem live : p ∈ P₁ ↔ p ∈ P ∧ π p ∈ H := by
  constructor
  · intro i'
    obtain ⟨l,q,k',t'⟩ := mem_sep.mp i'
    exact ⟨l,(pair_graphOn.mp t').2 ▸ k'⟩
  rintro ⟨i',j'⟩
  exact mem_sep.mpr ⟨i',_,j',pair_graphOn.mpr ⟨i',rfl⟩⟩

theorem exact_data (e : Exact M P R Q S π) (g : Generic M P R G) :
    QuotientData M P R G Q S (project Q S G π) π := by
  refine ⟨e.source,e.target,g,e.generic g,e.inside g,e.graph,fun _ => e.image g,?_⟩
  intro p i' q k'
  obtain ⟨r,t',v⟩ := e.lift i' k'
  exact ⟨r,t',v.symm ▸ e.target.reflexive (e.target.left k')⟩

namespace QuotientData
variable (d : QuotientData M P R G Q S H π)
include d

theorem base : Base N₁ P₁ R₁ := by
  have m := d.target.zf d.part
  have u := d.target.ground d.part
  have l := read_mem m (u d.source.order.conditions) (d.target.generic_mem d.part) (u d.graph)
  refine ⟨m,l,m.intersection (u d.source.order.order) (m.product l l),
    fun _ i' => (mem_inter.mp i').2,?_,?_⟩
  · intro p i'
    exact mem_inter.mpr ⟨d.source.reflexive (live.mp i').1,pair_mem_prod.mpr ⟨i',i'⟩⟩
  intro p q r i' j'
  obtain ⟨h,v⟩ := mem_inter.mp i'
  obtain ⟨k,w⟩ := mem_inter.mp j'
  exact mem_inter.mpr ⟨d.source.chain h k,
    pair_mem_prod.mpr ⟨(pair_mem_prod.mp v).1,(pair_mem_prod.mp w).2⟩⟩

theorem cond (i' : p ∈ G) : p ∈ P₁ := live.mpr ⟨d.full.cond _ i',d.image _ i'⟩

theorem dense (h : D ∈ N₁) (l : Dense (fun p => p ∈ P₁) (relates R₁) D) :
    ∃ p ∈ G, p ∈ D := by
  have b' := d.source
  have u : D ⊆ P := fun _ i' => (live.mp (l.1 _ i')).1
  obtain ⟨T,k',w,eq⟩ := (nice_iff d.target d.part b'.order.conditions u).mp h
  let E := P.sep fun p => ∃ q ∈ P, pair p q ∈ R ∧
    ∃ x ∈ Q, pair p x ∈ graphOn P π ∧ pair q x ∈ T
  have e : Expressible (fun _ (v : Option (Fin 5) → Z) =>
    ∃ q ∈ v (some 0), pair (v none) q ∈ v (some 1) ∧
      ∃ x ∈ v (some 2), pair (v none) x ∈ v (some 3) ∧ pair q x ∈ v (some 4)) := by firstOrder
  have a' : E ∈ M := e.sep b'.model b'.order.conditions ![P,R,Q,graphOn P π,T] (by
    intro i; fin_cases i
    · exact b'.order.conditions
    · exact b'.order.order
    · exact d.target.order.conditions
    · exact d.graph
    · exact (mem_inter.mp k').2)
  have below (p) (i' : p ∈ G) : ∃ r ∈ E, relates R r p := by
    obtain ⟨q,j',r'⟩ := l.2.1 _ (d.cond i')
    have v := live.mp (l.1 _ j')
    rw [eq] at j'
    obtain ⟨_,x,hx,y'⟩ := mem_sep.mp j'
    obtain ⟨s,_,f',g'⟩ := d.part.directed _ v.2 _ hx
    obtain ⟨r,t',z'⟩ := d.lift _ v.1 _ f'
    have i := b'.left t'
    exact ⟨r,mem_sep.mpr ⟨i,q,v.1,t',_,d.target.left z',pair_graphOn.mpr ⟨i,rfl⟩,
      w v.1 (d.target.chain z' g') y'⟩,b'.chain t' (mem_inter.mp r').1⟩
  obtain ⟨p,i',j'⟩ := b'.meet d.full a' below
  obtain ⟨_,q,v,t',x,_,r',z'⟩ := mem_sep.mp j'
  rw [eq]
  exact ⟨q,d.full.upward _ i' _ v t',mem_sep.mpr ⟨v,_,d.image _ i',(pair_graphOn.mp r').2 ▸ z'⟩⟩
end QuotientData
end
end CanonicalContinuum.Intermediate
