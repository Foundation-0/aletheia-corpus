import V3Invariant.Down
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

open Limit.Packing
variable {r g Q E₀ : Z}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Referee
namespace Hereditarily
variable {h q r E₀ t Q L₀ : Z}

def Under (P R p : Z) := P.sep fun q => relates R q p
def OrderAt (P R p : Z) := R ∩ prod (Under P R p) (Under P R p)

theorem under_mem (b : Forcing.Base M P R) (a : p ∈ P) : Under P R p ∈ M := by
  have m := b.model
  have x := b.point a
  have y := b.order.order
  exact Rel.sep m b.order.conditions (by unfold relates; model)

theorem orderAt (b : Forcing.Base M P R) (a : p ∈ P) :
    Forcing.Base M (Under P R p) (OrderAt P R p) ∧
    Forcing.IsTop (Under P R p) (OrderAt P R p) p := by
  have x := under_mem b a
  have y : p ∈ Under P R p := mem_sep.mpr ⟨a,b.order.refl _ a⟩
  refine ⟨⟨b.model,x,b.model.intersection b.order.order (b.model.product x x),
    fun _ h=>(mem_inter.mp h).2,?_,?_⟩,y,?_⟩
  · intro q u
    exact mem_inter.mpr ⟨b.order.refl _ (mem_sep.mp u).1,pair_mem_prod.mpr ⟨u,u⟩⟩
  · intro q t r g h
    obtain ⟨v,e⟩ := mem_inter.mp g
    obtain ⟨s,c⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨b.order.trans _ _ _ v s,
      pair_mem_prod.mpr ⟨(pair_mem_prod.mp e).1,(pair_mem_prod.mp c).2⟩⟩
  exact fun _ i=>mem_inter.mpr ⟨(mem_sep.mp i).2,pair_mem_prod.mpr ⟨i,y⟩⟩

theorem restrict_generic (b : Forcing.Base M P R) (g : Generic M P R G) (a : p ∈ G) :
    Generic M (Under P R p) (OrderAt P R p) (G ∩ Under P R p) := by
  have y : p ∈ Under P R p := mem_sep.mpr ⟨g.cond _ a,b.order.refl _ (g.cond _ a)⟩
  refine ⟨⟨p,mem_inter.mpr ⟨a,y⟩⟩,fun _ i=>(mem_inter.mp i).2,?_,?_,?_⟩
  · intro x i z j t
    exact mem_inter.mpr ⟨g.upward _ (mem_inter.mp i).1 _ (mem_sep.mp j).1 (mem_inter.mp t).1,j⟩
  · intro x i z j
    obtain ⟨t,h,c,d⟩ := g.directed _ (mem_inter.mp i).1 _ (mem_inter.mp j).1
    have e : t ∈ Under P R p :=
      mem_sep.mpr ⟨g.cond _ h,b.order.trans _ _ _ c (mem_sep.mp (mem_inter.mp i).2).2⟩
    exact ⟨_,mem_inter.mpr ⟨h,e⟩,mem_inter.mpr
      ⟨c,pair_mem_prod.mpr ⟨e,(mem_inter.mp i).2⟩⟩,mem_inter.mpr
      ⟨d,pair_mem_prod.mpr ⟨e,(mem_inter.mp j).2⟩⟩⟩
  intro D d s
  obtain ⟨q,h,t⟩ := b.below g d a fun q u v=>by
    obtain ⟨r,z,w⟩ := s.2.1 q (mem_sep.mpr ⟨u,v⟩)
    exact ⟨_,z,(mem_inter.mp w).1⟩
  exact ⟨q,mem_inter.mpr ⟨h,s.1 _ t⟩,t⟩

theorem restrict_eq (b : Forcing.Base M P R) (g : Generic M P R G) (a : p ∈ G) :
    extension M G = extension M (G ∩ Under P R p) := by
  have v := (orderAt b (g.cond _ a)).1
  have c := restrict_generic b g a
  have j := v.zf c
  have d := v.ground c b.order.conditions
  have q := v.ground c b.order.order
  have y := v.generic_mem c
  have e : G = P.sep (fun z=>∃ x ∈ G ∩ Under P R p, relates R x z) := by
    ext z
    rw [mem_sep]
    constructor
    · intro h
      obtain ⟨x,u,w,t⟩ := g.directed _ h _ a
      exact ⟨g.cond _ h,x,mem_inter.mpr ⟨u,mem_sep.mpr ⟨g.cond _ u,t⟩⟩,w⟩
    rintro ⟨h,x,u,t⟩
    exact g.upward _ (mem_inter.mp u).1 _ h t
  have h : G ∈ extension M (G ∩ Under P R p) := by
    nth_rw 2 [e]
    exact Rel.sep j d (p:=fun z=>∃ x ∈ G ∩ Under P R p, relates R x z) (by unfold relates; model)
  refine le_antisymm (extension_inside j (v.ground c) h)
    (extension_inside (b.zf g) (b.ground g) ?_)
  exact (b.zf g).intersection (b.generic_mem g) (b.ground g v.order.conditions)

theorem with_top (v : Geology.Ground M V) :
    ∃ P R G t, Forcing.Base M P R ∧ Generic M P R G ∧ Forcing.IsTop P R t ∧
      V = extension M G := by
  obtain ⟨_,_,_,b,g,rfl⟩ := v.2
  obtain ⟨p,a⟩ := g.nonempty
  obtain ⟨u,h⟩ := orderAt b (g.cond _ a)
  exact ⟨_,_,_,p,u,restrict_generic b g a,h,restrict_eq b g a⟩

end Hereditarily
end
end V3Invariant
