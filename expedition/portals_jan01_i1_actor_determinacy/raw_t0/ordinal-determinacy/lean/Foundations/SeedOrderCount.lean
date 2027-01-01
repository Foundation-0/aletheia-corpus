import Foundations.OrderCovered

/-! Direct images of arbitrary subsets of U. The inverse graph
in the forcing extension reflects countability. -/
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

theorem space_map (h : U ∈ M) :
    w.map (CountableIn M U) = CountableIn w.target (w.map U) := by
  have m := w.model.1
  have a := countable_in m h
  have c := (ClubCode.space_code (ι := Fin 3) 0 1 2).transfer w.elem m.trans w.trans
    ![omegaZ,U,CountableIn M U] (by intro i; fin_cases i; exact m.omega_mem; exact h; exact a)
  have r : ClubCode.Space w.target (w.map omegaZ) (w.map U) (w.map (CountableIn M U)) :=
    c.mp (ClubCode.space _ _)
  have e : w.map omegaZ = omegaZ := w.image.omega
  rw [e] at r
  exact ClubCode.unique w.model_target.1 (w.elem.maps a) r

theorem graph_mem (h : U ∈ M) : graphOn U w.map ∈ extension M g := by
  obtain ⟨n,hn,r⟩ := map_name w.model w.card h
  exact (eval_extension _ _ _).mpr ⟨_,hn,r _ w⟩

theorem image_in (h : U ∈ M) (s : S ⊆ U) (i : x ∈ U) :
    w.map x ∈ imageSupport w.map S ↔ x ∈ S := by
  constructor
  · intro e
    obtain ⟨a,q⟩ := mem_range.mp e
    have m := w.model.1
    have t : a.val = x := w.image.inj (m.trans _ h (s a.property)) (m.trans _ h i) q
    exact t ▸ a.property
  exact fun l => mem_range.mpr ⟨⟨_,l⟩,rfl⟩

theorem direct_count (h : U ∈ M) (p : S ∈ CountableIn (extension M g) U) :
    imageSupport w.map S ∈ CountableIn (extension M g) (w.map U) := by
  obtain ⟨i,s⟩ := countable_parts p
  have v := w.forcing.zf w.gen
  have t := graph_mem w h
  have k := w.internal (w.elem.maps h)
  have r : imageSupport w.map S = values S (w.map U) (graphOn U w.map) :=
    ((range_test w h s (b := values S (w.map U) (graphOn U w.map))
      (fun _ j => (mem_sep.mp j).1)).mp (fun _ j => mem_sep.trans (and_iff_right j))).symm
  rw [r]
  exact count_of_lists v (values_mem v i k t) (fun _ j => (mem_sep.mp j).1)
    (values_list v i k t (lists_of_count v p) (isFunc_unique (direct_onto w.map U).1))

theorem pre_count (h : U ∈ M) (p : T ∈ CountableIn (extension M g) (w.map U))
    (i : T ⊆ imageSupport w.map U) :
    ∃ S ∈ CountableIn (extension M g) U, imageSupport w.map S = T := by
  let B := filterPairs (prod (w.map U) U) fun y x => pair x y ∈ graphOn U w.map
  have v := w.forcing.zf w.gen
  have t := graph_mem w h
  have k := w.internal (w.elem.maps h)
  have u := w.forcing.ground w.gen h
  have j : B ∈ extension M g := by
    apply Tower.table_mem v (v.product k u) ![graphOn U w.map]
      (by intro l; fin_cases l; exact t) _ (fun _ r =>
        pair (r none) (r (some none)) ∈ r (some (some (some 0))))
    · firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  have b : UniqueValues B := by
    intro y x z e f
    obtain ⟨a,l⟩ := pair_graphOn.mp (pair_filterPairs.mp e).2
    obtain ⟨c,r⟩ := pair_graphOn.mp (pair_filterPairs.mp f).2
    have m := w.model.1
    exact w.image.inj (m.trans _ h a) (m.trans _ h c) (l.symm.trans r)
  have hm := (countable_parts p).1
  refine ⟨values T U B,count_of_lists v (values_mem v hm u j) (fun _ e => (mem_sep.mp e).1)
    (values_list v hm u j (lists_of_count v p) b),?_⟩
  ext x
  constructor
  · intro l
    obtain ⟨z,rfl⟩ := mem_range.mp l
    obtain ⟨_,_,a,q⟩ := mem_sep.mp z.property
    exact (pair_graphOn.mp (pair_filterPairs.mp q).2).2 ▸ a
  intro l
  obtain ⟨z,rfl⟩ := mem_range.mp (i l)
  have y := (countable_parts p).2 l
  exact mem_range.mpr ⟨⟨_,mem_sep.mpr ⟨z.property,_,l,pair_filterPairs.mpr
    ⟨pair_mem_prod.mpr ⟨y,z.property⟩,pair_graphOn.mpr ⟨z.property,rfl⟩⟩⟩⟩,rfl⟩

end
end UniversalDet.Foundations.SeedOrder
