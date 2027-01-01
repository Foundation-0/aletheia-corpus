import Foundations.SeedOrderIndependent

/-! Every point obtained in one tower generic gives a support
whose pointwise image is a condition for every generic. -/
namespace UniversalDet.Foundations.SeedOrder
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
variable {Γ Δ σ τ u v : Z}
open Blend
variable {β' ξ : Ord}
open Foundation
open OrderTest

structure Support (M : Z) (κ : Ord) (U Γ S : Z) : Prop where
  member : S ∈ M
  sub : S ⊆ U
  small : SmallSet M (rankIn M κ) S
  stable : Stable U Γ S

variable (w : Founded M κ g)

theorem support_of_point (b : Basis M U Γ) (h : Poveda.Point w U (conditions M U Γ) S) :
    Support M κ U Γ S :=
  ⟨h.member,h.sub,h.small,(stable_iff w b h.sub).mpr
    ((map_iff w b ((Persist.club_image w.model.1 w.image w.model_target.1 b.levels.member
      b.club).domain h.cond)).mp h.cond)⟩

theorem small_domain (h : S ∈ M) (s : SmallSet M (rankIn M κ) S) :
    imageSupport w.map S ∈ w.map (CountableIn M S) := by
  obtain ⟨I,i,f,t,o⟩ := s
  have m := w.model.1
  refine push_seed w h t (countable_in m h) (w.toRun.full i) o ?_
  intro a j
  have hm := (countable_parts j).1
  have v := values_mem m hm h t
  have d : values a S f ⊆ S := by unfold values; exact sep_subset
  have r := values_list m hm h t (lists_of_count m j) (isFunc_unique o.1)
  exact ⟨_,count_of_lists m v d r,fun _ a => d a,fun _ k => mem_sep.trans (and_iff_right k)⟩

theorem domain (s : Support M κ U Γ S) (h : A ∈ M) (l : A ⊆ S) :
    imageSupport w.map A ∈ w.map (CountableIn M S) := by
  have m := w.model.1
  have k := Magidor.cut m w.card
  have a := small_domain w h (small_sub m k h l s.small)
  rw [space_map w h] at a
  rw [space_map w s.member]
  exact count_mono a (Persist.map_subset m w.image h s.member l)

theorem image_cond (b : Basis M U Γ) (s : Support M κ U Γ S) :
    imageSupport w.map S ∈ w.map (conditions M U Γ) := by
  have i := small_domain w s.member s.small
  rw [space_map w s.member] at i
  have t := Persist.map_subset w.model.1 w.image s.member b.levels.member s.sub
  exact (map_iff w b (count_mono i t)).mpr ((stable_iff w b s.sub).mp s.stable)

theorem reflected (h : U ∈ M) (i : X ⊆ U) (j : Y ⊆ U)
    (s : imageSupport w.map X ⊆ imageSupport w.map Y) : X ⊆ Y :=
  fun _ x => (image_in w h j (i x)).mp (s (mem_range.mpr ⟨⟨_,x⟩,rfl⟩))

theorem local_of_read (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (ρ : Rich M κ U Γ J L) (x : X ∈ M) (o : X.IsOrdinal)
    (s : Support M κ U Γ S) (l : A ⊆ S)
    (r : Reads w.target (w.map (conditions M U Γ)) (relation w (conditions M U Γ))
      (filterName (w.map (conditions M U Γ))) (w.map X) (imageSupport w.map A) a) :
    Local (extension M g) (rankIn M κ) U Γ X A a := by
  have b := ρ.prepared.basis
  have h := b.levels.member
  have t : (w.target : Set Z).Countable := (extension_countable cnt g).mono (fun _ i => w.internal i)
  obtain ⟨_,i,rfl⟩ := (reads_iff (ρ.site.base w) t (w.elem.maps x)).mp r
  have j := i.2.2 _ (image_cond w b s) (fun _ q => subset_seed _ l q)
  obtain ⟨p,u,rfl⟩ := pre_sample w cnt unb b i.1 (fun _ q => subset_seed _ s.sub (j _ q))
  have z := reflected w h (Blend.inside u) s.sub (fun _ q => j _ q)
  refine ⟨p,⟨u,fun _ q => reflected w h (fun _ j => s.sub (l j)) (Blend.inside u)
    (fun _ v => i.2.1 _ v) q,?_⟩,score_eq w cnt unb ρ x o s.member s.small s.sub u z⟩
  intro q e y a k
  have g := (sample_iff w cnt unb b (parts e).1).mp e
  exact (image_in w h (Blend.inside e) (Blend.inside u k)).mp
    (i.2.2 _ g (fun _ t => subset_seed w.map (fun _ v => y _ v : A ⊆ q) t)
      _ (mem_range.mpr ⟨⟨_,k⟩,rfl⟩))

end
end UniversalDet.Foundations.SeedOrder
