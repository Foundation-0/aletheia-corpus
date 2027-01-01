import Foundations.PartialsExtend

/-! A directed family of partial generics meeting every ground
requirement at a cut gives a generic at that cut. -/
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

theorem collected (m : ModelsZF M) (hb : β.toZFSet ∈ M)
    (s : ∀ H ∈ F, ∃ α ≤ β, LevyGeneric M α H)
    (dir : ∀ G ∈ F, ∀ H ∈ F, ∃ J ∈ F, G ⊆ J ∧ H ⊆ J)
    (hit : ∀ D ∈ openSets M (levy β) (reverse (levy β)), ∃ H ∈ F, ∃ p ∈ H, p ∈ D) :
    LevyGeneric M β (⋃₀ F) := by
  have b := levy_order m hb
  obtain ⟨H,hH,p,hp,_⟩ := hit _ (Persist.dense_self b)
  have c {x} (hx : x ∈ ⋃₀ F) : x ∈ levy β := by
    obtain ⟨A,u,v⟩ := mem_sUnion.mp hx
    obtain ⟨_,l,h⟩ := s _ u
    exact levy_mono l (h.cond _ v)
  refine ⟨⟨_,mem_sUnion.mpr ⟨_,hH,hp⟩⟩,fun _ a => c a,?_,?_,?_⟩
  · intro x hx y hy t
    obtain ⟨A,u,v⟩ := mem_sUnion.mp hx
    obtain ⟨α,_,h⟩ := s _ u
    have j := (reverse_mem.mp t).2.2
    have a := levy_bound (levy_mem.mp (h.cond _ v))
    exact mem_sUnion.mpr ⟨_,u,up h v
      (restrict_columns hy (fun _ l => l) (fun _ l => a (j l))) j⟩
  · intro x hx y hy
    obtain ⟨A,u,v⟩ := mem_sUnion.mp hx
    obtain ⟨B,i,j⟩ := mem_sUnion.mp hy
    obtain ⟨J,o,q,r⟩ := dir _ u _ i
    obtain ⟨α,l,h⟩ := s _ o
    obtain ⟨z,hz,e,t⟩ := together h (q v) (r j)
    have a := levy_mono l (h.cond _ hz)
    exact ⟨_,mem_sUnion.mpr ⟨_,o,hz⟩,reverse_mem.mpr ⟨a,c hx,e⟩,reverse_mem.mpr ⟨a,c hy,t⟩⟩
  intro D hd d
  obtain ⟨A,u,x,v,i⟩ := hit _ (openSets_iff.mpr ⟨hd,d⟩)
  exact ⟨_,mem_sUnion.mpr ⟨_,u,v⟩,i⟩

theorem full (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (f : RevGen (extension M g) (conditions M κ (extension M g)) F) :
    LevyGeneric M κ (⋃₀ F) := by
  have m := w.model.1
  have b := base w
  have sk := w.card
  refine collected m sk.2.1.1 ?_ (fun _ a _ d => together f a d) ?_
  · intro H h
    obtain ⟨_,α,l,t⟩ := inside.mp (f.cond _ h)
    exact ⟨_,l.le,t⟩
  intro D hd
  have c : Expressible (fun _ (u : Option (Fin 1) → Z) =>
    ∃ p ∈ u none, p ∈ u (some 0)) := by firstOrder
  have k := c.sep b.model b.order.conditions (fun _ => D)
    (fun _ => w.forcing.ground w.gen (openSets_iff.mp hd).1)
  obtain ⟨G,hG,j⟩ := revMeet b.model b.order.conditions f k sep_subset (by
    intro H h
    obtain ⟨z,α,l,t⟩ := inside.mp (f.cond _ h)
    obtain ⟨p,hp,G,hg,y,r⟩ := hit w cnt l le_rfl (sk.2.1.limit m sk.1.le) sk.1 t z hd
    exact ⟨_,mem_sep.mpr ⟨hg,_,r,hp⟩,y⟩)
  exact ⟨_,hG,(mem_sep.mp j).2⟩

end
end UniversalDet.Foundations.Partials
