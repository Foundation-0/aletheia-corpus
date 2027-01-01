import Foundations.PartialsMaster
import Foundations.StructuralTowers

/-! The tower side of Berkeley Theorem 2.32. -/
namespace UniversalDet.Foundations.Partials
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

theorem proper (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) :
    Sealing.Proper (extension M g) (body M κ g) (reverse (body M κ g)) := by
  intro H h
  let P := body M κ g
  let X := P ∪ requests M κ g
  let U := X ∪ rankIn M κ
  have v := w.forcing.zfc w.gen w.model.2
  have b := base w
  have hp := b.order.conditions
  have hx := v.1.un hp (openSets_in v.1 hp b.order.order)
  have hu := v.1.un hx (w.forcing.ground w.gen (w.model.1.rank_mem w.card.2.1.1))
  have s : X ⊆ U := fun _ t => mem_union.mpr (.inl t)
  have i : P ⊆ U := fun _ t => s (mem_union.mpr (.inl t))
  have c := prepared w cnt unb hu (fun _ t => mem_union.mpr (.inr t)) i
  obtain ⟨C,cl,d⟩ := c.and v hu (contains_on v hu (i h))
  obtain ⟨B,z,j⟩ := club_project v hx hu s cl
  refine ⟨_,z,?_⟩
  intro a ha
  obtain ⟨u,t,rfl⟩ := j _ ha
  obtain ⟨⟨β,k⟩,x⟩ := d _ t
  obtain ⟨J,hJ,_,q,r⟩ := k.master w cnt (cl.domain t) h x
  refine mem_sep.mpr ⟨z.domain ha,_,hJ,reverse_mem.mpr ⟨hJ,h,q⟩,?_⟩
  intro Y y e
  obtain ⟨G,l,a,m,p⟩ := r _ (mem_inter.mp y).1 e
  exact ⟨_,mem_inter.mpr ⟨l,mem_union.mpr (.inl a)⟩,a,m,reverse_mem.mpr ⟨hJ,a,p⟩⟩

theorem tower_side (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ)
    (t : Generic M (space M κ) (Tower.order M κ) g) :
    ∃ F, RevGen (extension M g) (body M κ g) F ∧ LevyGeneric M κ (⋃₀ F) ∧
      Sealing.ProperExtension (extension M g) (extension (extension M g) F) := by
  let w : Founded M κ g := ⟨⟨m,sk,t⟩,precipitous m cnt unb sk _ t⟩
  obtain ⟨F,h,_⟩ := (base w).through (extension_countable cnt g) (top w).1
  exact ⟨_,h,full w cnt h,_,_,_,_,base w,top w,proper w cnt unb,h,rfl⟩

end
end UniversalDet.Foundations.Partials
