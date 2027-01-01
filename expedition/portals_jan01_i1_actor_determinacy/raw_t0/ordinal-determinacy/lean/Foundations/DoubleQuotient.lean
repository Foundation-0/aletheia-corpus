import Foundations.DoubleRecover
import UniversalDet.IterationSeparative

/-! The quotient over a given collapse filter. Its relation will
also be used in the separative modification. -/
namespace UniversalDet.Foundations.Double
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Search.Code.Collapse Limit.Packing
variable {γ μ : Ord}
open Fusion
variable {τ σ ν u v : Z}

def Admits (P R T H r : Z) :=
  ∀ x ∈ H, ∃ u ∈ P, relates R u r ∧ pair x u ∈ T

def quotient (M : Z) (κ : Ord) (H : Z) :=
  (nodes M κ).sep (Admits (nodes M κ) (steps M κ) (table M κ) H)

abbrev restricted (M : Z) (κ : Ord) (H : Z) :=
  Successor.induced (steps M κ) (quotient M κ H)
abbrev relation (M : Z) (κ : Ord) (H : Z) :=
  sepOrder (quotient M κ H) (restricted M κ H)

theorem quotient_mem (v : ModelsZF V) (hp : P ∈ V) (hr : R ∈ V) (ht : T ∈ V) (hh : H ∈ V) :
    P.sep (Admits P R T H) ∈ V := by
  have c : Expressible (fun _ (u : Option (Fin 4) → Z) =>
      Admits (u (some 0)) (u (some 1)) (u (some 2)) (u (some 3)) (u none)) := by
    unfold Admits relates
    firstOrder
  exact c.sep v hp ![P,R,T,H] (by intro i; fin_cases i; exact hp; exact hr; exact ht; exact hh)

theorem quotient_sub : quotient M κ H ⊆ nodes M κ := by
  unfold quotient; exact sep_subset

namespace Ground
variable (d : Ground M κ)
include d

theorem keep (gen : Gen M κ g) (f : Second M κ g F) :
    joined M κ g F ⊆ quotient M κ (⋃₀ F) := by
  have j := d.generic gen f
  intro r h
  refine mem_sep.mpr ⟨j.cond _ h,?_⟩
  intro x l
  have a := (d.full gen f).cond _ l
  obtain ⟨q,u,e⟩ := (d.read gen f a).mp l
  obtain ⟨z,k,t,i⟩ := j.directed _ h _ u
  exact ⟨_,j.cond _ k,t,d.monotone a i e⟩

theorem raw (h : LevyGeneric M κ H) :
    Base (extension M H) (quotient M κ H) (restricted M κ H) := by
  have v := d.collapse.zf h
  have i := d.collapse.ground h
  have b : Base (extension M H) (nodes M κ) (steps M κ) :=
    ⟨v,i d.nodes_mem,i d.steps_mem,d.base.order.domain,d.base.order.refl,d.base.order.trans⟩
  exact Persist.restrict_base b (quotient_mem v (i d.nodes_mem) (i d.steps_mem)
    (i d.table_mem) (d.collapse.generic_mem h)) quotient_sub

theorem residual_base (h : LevyGeneric M κ H) :
    Base (extension M H) (quotient M κ H) (relation M κ H) :=
  sepOrder_base (d.raw h)

theorem upward (hr : r ∈ quotient M κ H) (l : relates (steps M κ) r t) :
    t ∈ quotient M κ H := by
  refine mem_sep.mpr ⟨d.base.right l,?_⟩
  intro x hx
  obtain ⟨_,a,b,c⟩ := (mem_sep.mp hr).2 _ hx
  exact ⟨_,a,d.base.chain b l,c⟩

theorem residual_top (h : LevyGeneric M κ H) (i : r ∈ quotient M κ H) :
    IsTop (quotient M κ H) (relation M κ H) unitNode := by
  have t := d.upward i (d.greatest.2 _ (quotient_sub i))
  exact ⟨t,fun _ a => relates_star (d.raw h)
    (Successor.imposed.mpr ⟨d.greatest.2 _ (quotient_sub a),a,t⟩)⟩

end Ground
end
end UniversalDet.Foundations.Double
