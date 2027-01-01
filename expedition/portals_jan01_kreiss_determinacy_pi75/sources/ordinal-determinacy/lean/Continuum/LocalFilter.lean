import Continuum.TwoNameTest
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

def sectionAt (P R p : Z) := P.sep fun q => relates R q p
def upward (P R H : Z) := P.sep fun q => ∃ r ∈ H, relates R r q
local notation "L₀" => sectionAt P R p
local notation "R₀" => induced R L₀
local notation "A₀" => upward P R H

theorem section_mem (b : Base M P R) (k : p ∈ P) : L₀ ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      relates (v (some 0)) (v none) (v (some 1))) := by unfold relates; firstOrder
  exact c.sep b.model b.order.conditions ![R,p] (by
    intro i; fin_cases i; exact b.order.order; exact b.point k)

theorem upward_mem (m : ModelsZF V) (p' : P ∈ V) (r' : R ∈ V) (h : H ∈ V) : A₀ ∈ V := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ r ∈ v (some 0), relates (v (some 1)) r (v none)) := by unfold relates; firstOrder
  exact c.sep m p' ![H,R] (by intro i; fin_cases i; exact h; exact r')

theorem portion (w : Step M P R t α) (k : p ∈ P) : Step M L₀ R₀ p α := by
  have b := w.base
  have z : p ∈ L₀ := mem_sep.mpr ⟨k,b.reflexive k⟩
  have d := UniversalDet.Fixed.induced_base b (section_mem b k) sep_subset
  refine ⟨w.toWorld,d,⟨z,fun _ h => imposed.mpr ⟨(mem_sep.mp h).2,h,z⟩⟩,?_⟩
  intro f a h
  let g : Play (Letter P) := fun n => ⟨_,(mem_sep.mp (f n).property).1⟩
  obtain ⟨r,j,u⟩ := w.closed g a (fun n => (imposed.mp (h n)).1)
  have i : r ∈ L₀ := mem_sep.mpr ⟨j,b.chain (u 0) (mem_sep.mp (f 0).property).2⟩
  exact ⟨_,i,fun n => imposed.mpr ⟨u n,i,(f n).property⟩⟩

theorem enlarge (b : Base M P R) (s : H ⊆ L₀) (z : p ∈ H) (r : Refines H R₀) :
    A₀ ⊆ P ∧ p ∈ A₀ ∧ Refines A₀ R ∧ H ⊆ A₀ := by
  have i : H ⊆ A₀ := fun x h =>
    mem_sep.mpr ⟨(mem_sep.mp (s h)).1,x,h,b.reflexive (mem_sep.mp (s h)).1⟩
  refine ⟨sep_subset,i z,?_,i⟩
  intro x a y d
  obtain ⟨_,u,w,l⟩ := mem_sep.mp a
  obtain ⟨_,v,h,k⟩ := mem_sep.mp d
  obtain ⟨t,j,f,g⟩ := r _ w _ h
  exact ⟨_,i j,b.chain (imposed.mp f).1 l,b.chain (imposed.mp g).1 k⟩

theorem cone_generic (w : Step M P R t α) (k : p ∈ P) (g : Forcing.Generic M L₀ R₀ H) :
    Forcing.Generic M P R A₀ ∧ p ∈ A₀ ∧ extension M H = extension M A₀ := by
  have v := portion w k
  have b := w.base
  have l := v.top.member g
  obtain ⟨s,z,r,i⟩ := enlarge b (fun _ h => g.cond _ h) l g.directed
  have j : Forcing.Generic M P R A₀ := by
    refine ⟨⟨p,z⟩,fun _ h => s h,?_,r,?_⟩
    · intro x a y d u
      obtain ⟨_,q,h,f⟩ := mem_sep.mp a
      exact mem_sep.mpr ⟨d,q,h,b.chain f u⟩
    intro D d e
    obtain ⟨x,a,h⟩ := v.base.meet g d (by
      intro x a
      obtain ⟨m,u⟩ := mem_sep.mp (g.cond _ a)
      obtain ⟨y,h,t⟩ := e.2.1 _ m
      exact ⟨_,h,imposed.mpr ⟨t,mem_sep.mpr ⟨b.left t,b.chain t u⟩,g.cond _ a⟩⟩)
    exact ⟨_,i a,h⟩
  have eq : H = A₀ ∩ L₀ := by
    ext x
    constructor
    · exact fun a => mem_inter.mpr ⟨i a,g.cond _ a⟩
    intro a
    obtain ⟨s,h⟩ := mem_inter.mp a
    obtain ⟨_,y,v,t⟩ := mem_sep.mp s
    exact g.upward _ v _ h (imposed.mpr ⟨t,g.cond _ v,h⟩)
  have h : H ∈ extension M A₀ := by
    have u := (b.zf j).intersection (b.generic_mem j) (b.ground j (section_mem b k))
    rwa [← eq] at u
  have d := v.base.ground g
  have u := upward_mem (v.base.zf g) (d b.order.conditions) (d b.order.order) (v.base.generic_mem g)
  exact ⟨j,z,ZFSet.ext fun _ => ⟨fun x => extension_inside (b.zf j) (b.ground j) h x,
    fun x => extension_inside (v.base.zf g) d u x⟩⟩

end
end CanonicalContinuum.Reflection
