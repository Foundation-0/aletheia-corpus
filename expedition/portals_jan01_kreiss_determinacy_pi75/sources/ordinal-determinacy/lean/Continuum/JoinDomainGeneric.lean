import Continuum.JoinDomain
namespace CanonicalContinuum.Composition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {v w : Z}
local notation "Z₁" => extension M G
local notation "F₀" => prod G H
local notation "C₀" => prod P K
local notation "K₂" => prod K K

namespace Labelling
local notation "O" => pull K Q F S
local notation "J₀" => readBits K H F
variable (d : Labelling N K Q S F)
include d

theorem generic (h : Generic N Q S H) : Generic N K O J₀ := by
  refine ⟨?_,fun _ i => (mem_sep.mp i).1,?_,?_,?_⟩
  · obtain ⟨x,a⟩ := h.nonempty
    obtain ⟨_,_,j⟩ := d.onto.2 _ (h.cond _ a)
    exact ⟨_,(d.hit j).mpr a⟩
  · intro i a j k l
    obtain ⟨_,_,x⟩ := d.lookup (d.order.left l)
    obtain ⟨_,w,y⟩ := d.lookup k
    exact (d.hit y).mpr (h.upward _ ((d.hit x).mp a) _ w ((d.le x y).mp l))
  · intro i a j k
    obtain ⟨_,x,u,v⟩ := mem_sep.mp a
    obtain ⟨_,y,r,s⟩ := mem_sep.mp k
    obtain ⟨z,l,p,q⟩ := h.directed _ u _ r
    obtain ⟨_,_,w⟩ := d.onto.2 _ (h.cond _ l)
    exact ⟨_,(d.hit w).mpr l,(d.le w v).mpr p,(d.le w s).mpr q⟩
  intro D a t
  have b := d.base
  have k := projected_mem b.model b.order.conditions a d.graph
  have e (x) (u : x ∈ H) : ∃ y ∈ projected Q D F, relates S y x := by
    obtain ⟨i,l,v⟩ := d.onto.2 _ (h.cond _ u)
    obtain ⟨j,w,q⟩ := t.2.1 _ l
    obtain ⟨y,c,f⟩ := d.lookup (t.1 _ w)
    exact ⟨y,mem_sep.mpr ⟨c,j,w,f⟩,(d.le f v).mp q⟩
  obtain ⟨x,y,w⟩ := b.meet h k e
  obtain ⟨_,i,u,l⟩ := mem_sep.mp w
  exact ⟨_,(d.hit l).mpr y,u⟩

theorem same (h : Generic N Q S H) : extension N H = extension N J₀ := by
  have a := d.order
  have g := d.generic h
  have s := a.ground g
  have v := a.zf g
  have b := d.base
  have k := b.ground h
  have m := b.zf h
  have e : H = projected Q J₀ F := by
    ext x
    constructor
    · intro w
      obtain ⟨i,_,u⟩ := d.onto.2 _ (h.cond _ w)
      exact mem_sep.mpr ⟨h.cond _ w,i,(d.hit u).mpr w,u⟩
    intro w
    obtain ⟨_,_,y,l⟩ := mem_sep.mp w
    exact (d.hit l).mp y
  have j : H ∈ extension N J₀ := by
    have w := projected_mem v (s b.order.conditions) (a.generic_mem g) (s d.graph)
    rwa [← e] at w
  have l := read_mem m (k d.domain) (b.generic_mem h) (k d.graph)
  ext x
  exact ⟨fun i => evaluations_subset (eval_extension _ _) v s j i,
    fun i => evaluations_subset (eval_extension _ _) m k l i⟩

end Labelling

end
end CanonicalContinuum.Composition
