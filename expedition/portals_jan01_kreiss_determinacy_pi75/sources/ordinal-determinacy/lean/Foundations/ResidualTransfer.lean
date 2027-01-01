import Foundations.ResidualGrant

/-! Transfer the total master from a suitable pair of generics to
the initially given collapse filter by forcing a putative failure. -/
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

theorem grant_of_hits (d : Ground M κ) (gen : Gen M κ g) (j : Second M κ g J)
    (ht : t ∈ joined M κ g J) (hs : S ∈ rankIn M κ)
    (hits : ∀ D ∈ E, ∃ r ∈ joined M κ g J, r ∈ D ∩ S) :
    Grant M κ (⋃₀ J) t S E := by
  let H := ⋃₀ J
  let V := extension M H
  let G := joined M κ g J
  have h := d.full gen j
  have b := d.raw h
  have a := d.raw_generic gen j
  have cnt := extension_countable d.count H
  have hp := a.cond _ ht
  have tg := d.upward hp (d.greatest.2 _ (quotient_sub hp))
  have top : IsTop (Double.quotient M κ H) (restricted M κ H) unitNode :=
    ⟨tg,fun _ i => Successor.imposed.mpr ⟨d.greatest.2 _ (quotient_sub i),i,tg⟩⟩
  have old := (d.residual gen j).2.2.2.2.2
  have e := same_countable b.model (b.ground a) old (d.collapse.ground h (Preserve.low hs))
  have c : S ∈ CountableIn (extension V G) S := by
    rw [e]; exact (small_sets d gen j).1 _ hs
  have s : S ∩ G ∈ V := by
    have k := count_subset (b.zf a) c
      ((b.zf a).intersection (countable_parts c).1 (b.generic_mem a))
      (fun _ i => (mem_inter.mp i).1) (fun _ i => (mem_inter.mp i).1)
    rw [e] at k
    exact (countable_parts k).1
  obtain ⟨_,l,w⟩ := forces_members b top a s (fun _ i => (mem_inter.mp i).2)
  obtain ⟨_,k,y,z⟩ := a.directed _ ht _ l
  refine ⟨_,a.cond _ k,relates_star b y,?_⟩
  intro D hd
  obtain ⟨r,i,u⟩ := hits _ hd
  obtain ⟨p,q⟩ := mem_inter.mp u
  refine ⟨_,q,p,separate b cnt (a.cond _ k) (a.cond _ i) ?_⟩
  intro L m n
  exact w _ m (m.upward _ n _ (a.cond _ l) z) (mem_inter.mpr ⟨q,i⟩)

theorem Prepared.transfer (w : Prepared M κ β F) (h : LevyGeneric M κ H) (ht : t ∈ nodes M κ)
    (ready : ∀ x ∈ H, x ∈ levy β → RefinesAt M κ (rankIn M β) t x) :
    Grant M κ H t (rankIn M β) (tasks M κ F (rankIn M β)) := by
  by_contra fail
  obtain ⟨v,j,k⟩ := force_failure w.ground h ht (Preserve.low w.cut.1) w.tasks_mem fail
  obtain ⟨x,a,y,b,rfl⟩ := (band_split w.low.le).decompose h j
  obtain ⟨l,i⟩ := mem_inter.mp a
  obtain ⟨g,z,J,f,p,t,s⟩ := w.realize i (mem_inter.mp b).2 (ready _ l i)
  exact k _ (w.ground.full z f) p (grant_of_hits w.ground z f t w.cut.1 s)

end
end UniversalDet.Foundations.Residual
