import Foundations.ResidualPrescribe

/-! Find joined generics with a prescribed collapse condition while
simultaneously meeting every reflected dense set inside the trace. -/
namespace UniversalDet.Foundations.Residual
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
open Double
variable {s : Z}

def RefinesAt (M : Z) (κ : Ord) (S t x : Z) :=
  ∃ r ∈ S, relates (steps M κ) r t ∧ Covers M κ x r

structure Prepared (M : Z) (κ β : Ord) (F : Z) : Prop where
  ground : Ground M κ
  selector : Selector M κ F
  low : β < κ
  high : Ordinal.omega0 < β
  limit : IsSuccLimit β
  columns : ∀ x ∈ levy β, marked M κ x ∈ family M κ F (rankIn M β)

def tasks (M : Z) (κ : Ord) (F S : Z) := family M κ F S ∩ Double.requests M κ

namespace Prepared
variable (w : Prepared M κ β F)
include w

theorem cut : Simultaneous.Cut M κ (rankIn M β) :=
  Simultaneous.rank_cut w.ground.model.1 w.ground.card w.low w.limit

theorem tasks_mem : tasks M κ F (rankIn M β) ∈ M :=
  w.ground.model.1.intersection (family_mem w.ground w.selector (Preserve.low w.cut.1))
    w.ground.requests_mem

theorem realize (hx : x ∈ levy β) (hy : y ∈ band β κ)
    (e : RefinesAt M κ (rankIn M β) t x) :
    ∃ g, Gen M κ g ∧ ∃ J, Second M κ g J ∧ x ∪ y ∈ ⋃₀ J ∧ t ∈ joined M κ g J ∧
      ∀ D ∈ tasks M κ F (rankIn M β), ∃ r ∈ joined M κ g J, r ∈ D ∩ rankIn M β := by
  obtain ⟨r,s,l,k⟩ := e
  have a := w.ground.base.left l
  obtain ⟨p,τ,rfl⟩ := Double.parts a
  obtain ⟨g,z,h,u⟩ := master w.ground w.selector w.cut (Double.node.mp a).1 (fst_in w.cut.2.1 s)
  have v : Session M κ β F g :=
    ⟨w.ground,w.selector,z,w.low,w.high,w.limit,u,w.columns⟩
  obtain ⟨J,j,b,q,f⟩ := v.prescribe a s h hx hy k
  exact ⟨_,z,_,j,b,(w.ground.generic z j).upward _ q _ (w.ground.base.right l) l,
    fun _ i => f _ (mem_inter.mp i).1 (mem_inter.mp i).2⟩

end Prepared
end
end UniversalDet.Foundations.Residual
