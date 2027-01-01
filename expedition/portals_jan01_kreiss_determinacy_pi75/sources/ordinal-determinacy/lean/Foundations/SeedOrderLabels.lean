import Foundations.SeedOrderLift

/-! The ordinal labels are unchanged under the direct-image
order isomorphism, even for new subsets of the ground set. -/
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

variable (w : Founded M κ g)

theorem label_image (v : ModelsZF V) (d : ModelsZF D) (hu : U ∈ M) (l : S ⊆ U)
    (h : y ∈ S) (i : a ∈ V) (j : b ∈ D)
    (p : At V S y a) (q : At D (imageSupport w.map S) (w.map y) b) : a = b := by
  have m := w.model.1
  have t {x} (r : x ∈ S) := m.trans _ hu (l r)
  have k {x} (r : x ∈ S) : w.map x ∈ imageSupport w.map S := mem_range.mpr ⟨⟨_,r⟩,rfl⟩
  induction y using ZFSet.mem_wf.induction generalizing a b with
  | h y ih =>
    ext z
    constructor
    · intro r
      obtain ⟨x,hx,e,f⟩ := p.prev h i r
      have o := (pair_filterPairs.mp e).2
      have u := (w.elem.mem (t hx) (t h)).mp o
      obtain ⟨s,hb,g⟩ := q.next (k h) j (k hx) (edge (k h) (k hx) u)
      rw [ih _ o hx (v.trans _ i r) (d.trans _ j hb) f g]
      exact hb
    intro r
    obtain ⟨_,hx,e,f⟩ := q.prev (k h) j r
    obtain ⟨x,rfl⟩ := mem_range.mp hx
    have o := (w.elem.mem (t x.property) (t h)).mpr (pair_filterPairs.mp e).2
    obtain ⟨s,ha,g⟩ := p.next h i x.property (edge h x.property o)
    rw [← ih _ o x.property (v.trans _ i ha) (d.trans _ j r) g f]
    exact ha

theorem appears_image_iff (v : ModelsZF V) (d : ModelsZF D) (hu : U ∈ M)
    (l : S ⊆ U) (s : S ∈ V) (t : imageSupport w.map S ∈ D) :
    Appears V S a ↔ Appears D (imageSupport w.map S) a := by
  constructor
  · rintro ⟨y,h,p⟩
    have i : a ∈ V := by
      obtain ⟨_,b,_,r⟩ := p
      exact snd_in v.trans (v.trans _ b r)
    have k : w.map y ∈ imageSupport w.map S := mem_range.mpr ⟨⟨_,h⟩,rfl⟩
    obtain ⟨b,j,q⟩ := label_exists d t k
    exact ⟨_,k,(label_image w v d hu l h i j p q).symm ▸ q⟩
  rintro ⟨_,h,p⟩
  obtain ⟨y,rfl⟩ := mem_range.mp h
  have i : a ∈ D := by
    obtain ⟨_,b,_,r⟩ := p
    exact snd_in d.trans (d.trans _ b r)
  obtain ⟨b,j,q⟩ := label_exists v s y.property
  exact ⟨_,y.property,label_image w v d hu l y.property j i q p ▸ q⟩

theorem lift_trace (hu : U ∈ M) (hx : X ∈ M) (s : ⋃₀ G ⊆ U) :
    (⋃₀ lift w G) ∩ w.map X = imageSupport w.map ((⋃₀ G) ∩ X) := by
  rw [lift_union]
  ext z
  constructor
  · intro i
    obtain ⟨a,b⟩ := mem_inter.mp i
    obtain ⟨y,rfl⟩ := mem_range.mp a
    have k := (w.elem.mem (w.model.1.trans _ hu (s y.property)) hx).mpr b
    exact mem_range.mpr ⟨⟨_,mem_inter.mpr ⟨y.property,k⟩⟩,rfl⟩
  intro i
  obtain ⟨y,rfl⟩ := mem_range.mp i
  obtain ⟨a,b⟩ := mem_inter.mp y.property
  exact mem_inter.mpr ⟨mem_range.mpr ⟨⟨_,a⟩,rfl⟩,
    (w.elem.mem (w.model.1.trans _ hu (s a)) hx).mp b⟩

theorem event_lift (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (ρ : Rich M κ U Γ J L) (x : X ∈ M)
    (gen : Generic (extension M g) (over w U Γ) (rel w U Γ) G) :
    OrderTest.Event (extension (extension M g) G) G a X ↔
      OrderTest.Event (extension w.target (lift w G)) (lift w G) a (w.map X) := by
  have b := over_base w ρ.prepared.basis
  have r := lemma224 w cnt unb ρ gen
  have f := ρ.site.base w
  have i := b.generic_mem gen
  have j := f.generic_mem r
  have v := b.zf gen
  have d := f.zf r
  have l := b.ground gen (w.forcing.ground w.gen x)
  have t := f.ground r (w.elem.maps x)
  have h := ρ.site.levels.member
  have s : ⋃₀ G ⊆ U := by
    intro z hz
    obtain ⟨_,p,q⟩ := mem_sUnion.mp hz
    exact Blend.inside (gen.cond _ p) q
  have u := d.intersection (d.union _ j) t
  rw [lift_trace w h x s] at u
  rw [event_iff v i l,event_iff d j t,lift_trace w h x s]
  exact appears_image_iff w v d h (fun _ e => s (mem_inter.mp e).1)
    (v.intersection (v.union _ i) l) u

end
end UniversalDet.Foundations.SeedOrder
