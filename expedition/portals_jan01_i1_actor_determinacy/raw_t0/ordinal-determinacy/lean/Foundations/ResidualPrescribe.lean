import Foundations.ResidualUnion

/-! Impose any tail of a collapse condition once the initial part
has been placed in the starting partial generic. -/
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

namespace Session
variable (w : Session M κ β F g)
include w

theorem add_tail (h : H ∈ extension M g) (a : LevyGeneric M β H) (b : y ∈ band β κ) :
    ∃ G ∈ Body M κ g, H ⊆ G ∧ y ∈ G := by
  have d := w.ground
  let γ := max β (Order.succ y.rank)
  have lim := d.card.2.1.limit d.model.1 d.card.1.le
  have s : γ < κ := max_lt w.low (lim.succ_lt (condition_rank lim d.card.1 (mem_sep.mp b).1))
  have q : y ∈ band β γ := mem_sep.mpr
    ⟨restrict_rank (mem_sep.mp b).1 ((lt_succ _).trans_le (le_max_right _ _)),(mem_sep.mp b).2⟩
  obtain ⟨G,hg,f,k,u⟩ := Partials.add (d.run w.gen) (le_max_left _ _) s a h q
  have i : H ⊆ G := fun _ z => (mem_inter.mp (k.symm ▸ z : _ ∈ G ∩ levy β)).1
  exact ⟨_,Partials.inside.mpr ⟨hg,_,s,f⟩,i,u⟩

theorem prescribe (h : pair p τ ∈ nodes M κ) (s : pair p τ ∈ rankIn M β)
    (hp : p ∈ g) (hx : x ∈ levy β) (hy : y ∈ band β κ) (k : Covers M κ x (pair p τ)) :
    ∃ J, Second M κ g J ∧ x ∪ y ∈ ⋃₀ J ∧ pair p τ ∈ joined M κ g J ∧
      ∀ D ∈ family M κ F (rankIn M β), D ∈ Double.requests M κ →
        ∃ r ∈ joined M κ g J, r ∈ D ∩ rankIn M β := by
  have d := w.ground
  have b := Partials.base (d.run w.gen)
  obtain ⟨H,o,a,l,c⟩ := w.collect (block_val w.gen hp h s)
  obtain ⟨G,t,i,r⟩ := w.add_tail o a hy
  obtain ⟨J,j,v⟩ := b.through (extension_countable d.count g) t
  have u : val g τ ⊆ G := fun _ z => i (l z)
  have m := (Double.node.mp h).2.2 _ w.gen hp
  refine ⟨J,j,?_,join_iff.mpr ⟨h,hp,up j v m u⟩,?_⟩
  · have e := d.full w.gen j
    have z := u ((d.covers (levy_mono w.low.le hx) h).mp k _ w.gen hp)
    obtain ⟨_,f,x',y'⟩ := together e (mem_sUnion.mpr ⟨_,v,z⟩) (mem_sUnion.mpr ⟨_,v,r⟩)
    exact up e f ((band_split w.low.le).join _ hx _ hy)
      (fun _ g => (mem_union.mp g).elim (fun t => x' t) (fun t => y' t))
  intro D hd e
  obtain ⟨_,q,_,z,t'⟩ := c _ hd e
  have n := (openSets_iff.mp e).2.1 _ (mem_inter.mp z).1
  have r' := (Double.node.mp n).2.2 _ w.gen q
  exact ⟨_,join_iff.mpr ⟨n,q,up j v r' (fun _ a => i (t' a))⟩,z⟩

end Session
end
end UniversalDet.Foundations.Residual
