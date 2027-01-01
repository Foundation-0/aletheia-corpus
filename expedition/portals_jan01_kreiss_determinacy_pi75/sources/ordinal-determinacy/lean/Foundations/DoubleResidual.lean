import Foundations.DoubleLift

/-! The common extension as a quotient of the collapse extension.
This file does not assert properness. -/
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

namespace Ground
variable (d : Ground M κ)
include d

theorem raw_generic (gen : Gen M κ g) (f : Second M κ g F) :
    Generic (extension M (⋃₀ F)) (quotient M κ (⋃₀ F)) (restricted M κ (⋃₀ F))
      (joined M κ g F) := by
  have j := d.generic gen f
  have h := d.full gen f
  have i := d.keep gen f
  refine ⟨j.nonempty,fun _ k => i k,?_,?_,?_⟩
  · exact fun _ a _ b l => j.upward _ a _ (quotient_sub b) (Successor.imposed.mp l).1
  · intro x a y b
    obtain ⟨_,c,u,v⟩ := j.directed _ a _ b
    exact ⟨_,c,Successor.imposed.mpr ⟨u,i c,i a⟩,Successor.imposed.mpr ⟨v,i c,i b⟩⟩
  intro D hd e
  obtain ⟨U,u,n,_⟩ := positive_table d.collapse h hd d.nodes_mem
  have m : ∃ r ∈ joined M κ g F, r ∈ answers M κ U := by
    apply d.base.meet j (d.answers_mem u)
    intro y a
    obtain ⟨t,k,l⟩ := e.2.1 _ (i a)
    have b := e.1 _ k
    obtain ⟨x,hx,v⟩ := (n _ (quotient_sub b)).mp k
    obtain ⟨r,w,s,z⟩ := (mem_sep.mp b).2 _ hx
    exact ⟨_,mem_sep.mpr ⟨w,_,quotient_sub b,_,h.cond _ hx,v,s,z⟩,
      d.base.chain s (Successor.imposed.mp l).1⟩
  obtain ⟨r,a,b⟩ := m
  obtain ⟨t,k,x,l,v,w,z⟩ := (mem_sep.mp b).2
  exact ⟨_,j.upward _ a _ k w,(n _ k).mpr ⟨_,(d.read gen f l).mpr ⟨_,a,z⟩,v⟩⟩

theorem residual_generic (gen : Gen M κ g) (f : Second M κ g F) :
    Generic (extension M (⋃₀ F)) (quotient M κ (⋃₀ F)) (relation M κ (⋃₀ F))
      (joined M κ g F) :=
  sepOrder_generic (d.raw (d.full gen f)) (d.raw_generic gen f)

theorem residual_eq (gen : Gen M κ g) (f : Second M κ g F) :
    extension (extension M (⋃₀ F)) (joined M κ g F) = extension (extension M g) F := by
  have w := d.run gen
  have v := (Partials.base w).zf f
  have b := d.residual_base (d.full gen f)
  have j := d.residual_generic gen f
  have i : M ⊆ extension (extension M (⋃₀ F)) (joined M κ g F) :=
    fun _ l => b.ground j (d.collapse.ground (d.full gen f) l)
  exact ZFSet.ext fun _ => ⟨fun h => extension_inside v
      (Partials.collapse_sub w f) (d.inside gen f) h,
    fun h => d.minimal gen f (b.zf j) i (b.generic_mem j) h⟩

theorem residual (gen : Gen M κ g) (f : Second M κ g F) :
    let H := ⋃₀ F
    LevyGeneric M κ H ∧
    Base (extension M H) (quotient M κ H) (relation M κ H) ∧
    IsTop (quotient M κ H) (relation M κ H) unitNode ∧
    Generic (extension M H) (quotient M κ H) (relation M κ H) (joined M κ g F) ∧
    extension (extension M H) (joined M κ g F) = extension (extension M g) F ∧
    OldPlays (extension M H) (extension (extension M H) (joined M κ g F)) := by
  have h := d.full gen f
  obtain ⟨_,i⟩ := (d.generic gen f).nonempty
  refine ⟨h,d.residual_base h,d.residual_top h (d.keep gen f i),
    d.residual_generic gen f,d.residual_eq gen f,?_⟩
  rw [d.residual_eq gen f]
  exact Partials.old_collapse (d.run gen) d.count d.unb f

end Ground
end
end UniversalDet.Foundations.Double
