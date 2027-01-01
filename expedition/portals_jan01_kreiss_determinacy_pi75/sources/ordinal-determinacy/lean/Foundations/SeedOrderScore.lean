import Foundations.SeedOrderLabels

/-! Equality of the image score with the score computed on the
forcing of all countable samples in the tower extension. -/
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

abbrev upperScore (w : Founded M κ g) (U Γ X p : Z) :=
  score w.target (w.map (conditions M U Γ)) (relation w (conditions M U Γ))
    (w.map X) (imageSupport w.map p)

abbrev lowerScore (w : Founded M κ g) (U Γ X p : Z) :=
  score (extension M g) (over w U Γ) (rel w U Γ) X p

theorem upper_le (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (ρ : Rich M κ U Γ J L) (x : X ∈ M) (o : X.IsOrdinal) (i : p ∈ over w U Γ) :
    upperScore w U Γ X p ⊆ lowerScore w U Γ X p := by
  intro a h
  obtain ⟨y,r⟩ := mem_sep.mp h
  have t : Guard (extension M g) (over w U Γ) (rel w U Γ) p a X :=
    fun _ gen l => (event_lift w cnt unb ρ x gen).mpr
      (r _ (lemma224 w cnt unb ρ gen) (lift_mem w l))
  have v := w.internal (w.trans _ (w.elem.maps x) y)
  exact mem_sep.mpr ⟨t.lt (over_base w ρ.prepared.basis) (extension_countable cnt g)
    i (w.forcing.ground w.gen x) o v,t⟩

theorem upper_not_mem (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (ρ : Rich M κ U Γ J L) (x : X ∈ M) (o : X.IsOrdinal)
    (h : S ∈ M) (l : SmallSet M (rankIn M κ) S) (s : S ⊆ U)
    (i : p ∈ over w U Γ) (u : p ⊆ S) :
    upperScore w U Γ X p ∉ lowerScore w U Γ X p := by
  have b := ρ.prepared.basis
  have a := (sample_iff w cnt unb b (parts i).1).mp i
  obtain ⟨_,y,t,r,f⟩ := resolve_inside w cnt ρ x o h l s a (subset_seed _ u)
  obtain ⟨q,j,rfl⟩ := pre_sample w cnt unb b y t
  have v := (step w cnt unb b j i).mpr r
  obtain ⟨G,gen,k⟩ := (over_base w b).through (extension_countable cnt g) j
  have z := gen.upward _ k _ i v
  have d := ρ.site.base w
  have n : (w.target : Set Z).Countable := (extension_countable cnt g).mono (fun _ t => w.internal t)
  have e := f.sound d (w.elem.maps x) (score_mem d n (w.elem.maps x) a)
    (lemma224 w cnt unb ρ gen) (lift_mem w k)
  exact fun g' => e ((event_lift w cnt unb ρ x gen).mp ((mem_sep.mp g').2 _ gen z))

theorem score_eq (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (ρ : Rich M κ U Γ J L) (x : X ∈ M) (o : X.IsOrdinal)
    (h : S ∈ M) (l : SmallSet M (rankIn M κ) S) (s : S ⊆ U)
    (i : p ∈ over w U Γ) (u : p ⊆ S) :
    upperScore w U Γ X p = lowerScore w U Γ X p := by
  have a := score_ord (p := imageSupport w.map p) (ρ.site.base w) (w.elem.maps x)
    (maps_ordinal w.elem w.model.1.trans w.trans x o)
  have b := score_ord (p := p) (over_base w ρ.prepared.basis) (w.forcing.ground w.gen x) o
  exact subset_antisymm (upper_le w cnt unb ρ x o i)
    ((a.notMem_iff_subset b).mp (upper_not_mem w cnt unb ρ x o h l s i u))

end
end UniversalDet.Foundations.SeedOrder
