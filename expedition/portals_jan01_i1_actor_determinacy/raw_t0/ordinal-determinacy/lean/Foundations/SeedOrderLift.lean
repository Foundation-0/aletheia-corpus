import Foundations.SeedOrderStep

/-! Berkeley Lemma 2.24. Pull dense requirements back by the
restriction of the generic embedding to the ambient set. -/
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

abbrev lift (w : Founded M κ g) (G : Z) := imageSupport (imageSupport w.map) G

theorem lift_mem (h : p ∈ G) : imageSupport w.map p ∈ lift w G :=
  mem_range.mpr ⟨⟨_,h⟩,rfl⟩

theorem lift_union : ⋃₀ (lift w G) = imageSupport w.map (⋃₀ G) := by
  ext z
  constructor
  · intro h
    obtain ⟨_,p,q⟩ := mem_sUnion.mp h
    obtain ⟨i,rfl⟩ := mem_range.mp p
    exact subset_seed w.map (fun _ a => mem_sUnion.mpr ⟨_,i.property,a⟩) q
  intro h
  obtain ⟨i,rfl⟩ := mem_range.mp h
  obtain ⟨_,k,l⟩ := mem_sUnion.mp i.property
  exact mem_sUnion.mpr ⟨_,lift_mem w k,mem_range.mpr ⟨⟨_,l⟩,rfl⟩⟩

theorem hit (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (ρ : Rich M κ U Γ J L) (gen : Generic (extension M g) (over w U Γ) (rel w U Γ) G)
    (h : D ∈ w.target)
    (d : ∀ q ∈ w.map (conditions M U Γ), ∃ r ∈ D, relates (relation w (conditions M U Γ)) r q) :
    ∃ p ∈ lift w G, p ∈ D := by
  let P := conditions M U Γ
  let B := (over w U Γ).sep fun p => ∃ q ∈ D, q ∈ w.map P ∧ RangeTest (w.map U) (graphOn U w.map) p q
  have s := ρ.site
  have b := ρ.prepared.basis
  have f := over_base w b
  have u := s.levels.member
  have i := s.club.member
  have t : B ∈ extension M g := by
    have c : Expressible (fun _ (v : Option (Fin 4) → Z) =>
        ∃ q ∈ v (some 0), q ∈ v (some 1) ∧ RangeTest (v (some 2)) (v (some 3)) (v none) q) := by
      unfold RangeTest
      firstOrder
    exact c.sep f.model f.order.conditions ![D,w.map P,w.map U,graphOn U w.map] (by
      intro j; fin_cases j; exact w.internal h; exact w.internal (w.elem.maps i)
      exact w.internal (w.elem.maps u); exact graph_mem w u)
  have k := w.model.1.rank_mem w.card.2.1.1
  have a := amalgamates_map w.model.1 w.image k i ρ.amalgamates
  obtain ⟨p,j,e⟩ := f.meet gen t (by
    intro p hp
    have r := gen.cond _ hp
    have l := (sample_iff w cnt unb b (parts r).1).mp r
    have z := (covered_part w cnt unb s).mpr ⟨l,subset_seed _ (Blend.inside r)⟩
    obtain ⟨q,v,o,m⟩ := OrderTest.dense w.model_target.1 (w.elem.maps k)
      (w.elem.maps i) a (s.generic w unb) h d z
    obtain ⟨q',sub⟩ := (covered_part w cnt unb s).mp v
    obtain ⟨_,c,rfl⟩ := pre_sample w cnt unb b q' sub
    have e := (countable_parts ((s.image_club w).domain q')).2
    exact ⟨_,mem_sep.mpr ⟨c,_,o,q',(range_test w u (Blend.inside c) e).mpr rfl⟩,
      (step w cnt unb b c r).mpr (end_step.mpr ⟨q',l,m⟩)⟩)
  obtain ⟨p',_,r,l,v⟩ := mem_sep.mp e
  have z := (countable_parts ((s.image_club w).domain l)).2
  exact ⟨_,lift_mem w j,(range_test w u (Blend.inside p') z).mp v ▸ r⟩

theorem lemma224 (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (ρ : Rich M κ U Γ J L) (gen : Generic (extension M g) (over w U Γ) (rel w U Γ) G) :
    Generic w.target (w.map (conditions M U Γ)) (relation w (conditions M U Γ)) (lift w G) := by
  have b := ρ.prepared.basis
  have f {p} (i : p ∈ G) := (sample_iff w cnt unb b (parts (gen.cond _ i)).1).mp (gen.cond _ i)
  refine ⟨?_,?_,?_,?_,fun _ h d => hit w cnt unb ρ gen h d.2.1⟩
  · obtain ⟨_,i⟩ := gen.nonempty
    exact ⟨_,lift_mem w i⟩
  · intro p i
    obtain ⟨x,rfl⟩ := mem_range.mp i
    exact f x.property
  · intro p i q j r
    obtain ⟨x,rfl⟩ := mem_range.mp i
    have l := gen.cond _ x.property
    obtain ⟨_,t,rfl⟩ := pre_sample w cnt unb b j (fun _ a =>
      subset_seed w.map (Blend.inside l) ((end_step.mp r).2.2.1 _ a))
    exact lift_mem w (gen.upward _ x.property _ t ((step w cnt unb b l t).mpr r))
  intro p i q j
  obtain ⟨x,rfl⟩ := mem_range.mp i
  obtain ⟨y,rfl⟩ := mem_range.mp j
  obtain ⟨_,r,l,o⟩ := gen.directed _ x.property _ y.property
  have t {q} (h : q ∈ over w U Γ) := step w cnt unb b (gen.cond _ r) h
  exact ⟨_,lift_mem w r,(t (gen.cond _ x.property)).mp l,(t (gen.cond _ y.property)).mp o⟩

end
end UniversalDet.Foundations.SeedOrder
