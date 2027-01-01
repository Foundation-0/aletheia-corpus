import ExteriorHigh.FlowTree
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary Foundations.Band
open Foundations.Race (AtNode Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round init Upper Scale Logged Listed Interlace Low)
variable {M P X Y Z' C Q R S T E K U V G F A B I J L H D a w : Z}
variable {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j ρ : Z → Z}

variable {p q v z i k j' t f y x o u b c : Z}
open Descriptive

def Rich (M X A : Z) (χ : Ord) :=
  ∃ K : Z, ∃ μ : List (Letter X) → Z, System M X K χ μ ∧ Function.Injective μ ∧
    (∀ x : Play (Letter X), playZ x ∈ M →
      (WellFoundedTower M K (fun i => μ (prefixAt x i)) ↔ playZ x ∈ A)) ∧
    ∃ t : tree (Letter X × Letter K), treeZ t ∈ M ∧
      (∀ l : List (Letter X), ∃ B ∈ μ l, ∀ p ∈ B, pair (posZ l) p ∈ treeZ t) ∧
      ∀ x : Play (Letter X), playZ x ∈ M →
        (Projects t (Tracks M K) x ↔ playZ x ∈ A)

theorem Rich.forget {χ : Ord} (h : Rich M X A χ) : Homogeneous M X A χ := by
  obtain ⟨k,u,d,_,v⟩ := h
  exact ⟨k,u,d,v⟩

theorem slice_unique {l r : List (Letter X)}
    (a : p ∈ slice X K B (natZ l.length) (posZ l))
    (b : p ∈ slice X K B (natZ r.length) (posZ r)) : l = r := by
  obtain ⟨_,f,h⟩ := mem_sep.mp a
  obtain ⟨_,g,j⟩ := mem_sep.mp b
  have e : l.length = r.length := by
    obtain ⟨v,u,rfl⟩ := posZ_onto f
    exact u.symm.trans (natZ_inj.mp (length_of g)).symm
  apply List.ext_getElem e
  intro i hi hr
  obtain ⟨_,_,u,_,_,_,_,_,_,w,_,_,rfl,x⟩ := h _ (natZ_lt.mpr hi)
  obtain ⟨_,_,v,_,_,_,_,_,_,z,_,_,rfl,y⟩ := j _ (natZ_lt.mpr hr)
  have t := (f.2 _ (natZ_lt.mpr hi)).unique w z
  rw [x,y] at t
  exact Subtype.ext ((isFunc_unique (posZ_isFunc l) (posZ_at l i hi) u).trans
    ((pair_inj.mp (pair_inj.mp t).2).2.trans (isFunc_unique (posZ_isFunc r) v (posZ_at r i hr))))

namespace Walk
variable {s : Frame} (r : Walk M P X s)


theorem distinct (e : Envelope M X A s G) : Function.Injective r.label := by
  intro l t h
  have g := r.measure e l
  have b := r.slice_large e t
  rw [← h] at b
  obtain ⟨p,i⟩ := g.nonempty (g.inter _ (r.slice_large e l) _ b)
  exact slice_unique (mem_inter.mp i).1 (mem_inter.mp i).2
end Walk

end
end UniversalDet.ExteriorHigh.Flow
