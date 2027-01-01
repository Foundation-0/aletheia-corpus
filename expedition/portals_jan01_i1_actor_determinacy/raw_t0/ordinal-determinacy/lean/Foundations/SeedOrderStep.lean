import Foundations.SeedOrderSamples

/-! Characterize the pointwise images of conditions and their
order in the covered part of the image forcing. -/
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

theorem conditions_mem (m : ModelsZF M) (hu : U ∈ M) (hr : Γ ∈ M) : conditions M U Γ ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 1) → Z) => v (some 0) ∈ v none) := by firstOrder
  exact c.sep m (Tower.joint_mem m hu hr) (fun _ => ∅) (fun _ => m.empty)

theorem conditions_same (m : ModelsZF M) (sub : M ⊆ V) (old : OldPlays M V) (u : U ∈ M) :
    conditions V U Γ = conditions M U Γ := by
  unfold Blend.conditions Tower.joint
  rw [same_countable m sub old u]

variable (w : Founded M κ g)

theorem end_map (hu : U ∈ M) (hk : K ∈ M) (l : p ⊆ U) (r : q ⊆ U) :
    EndExtends K p q ↔ EndExtends (w.map K) (imageSupport w.map p) (imageSupport w.map q) := by
  have m := w.model.1
  have a := fun x (h : x ∈ U) => m.trans _ hu h
  constructor
  · intro e
    refine ⟨fun _ i => subset_seed _ (fun _ j => e.1 _ j : p ⊆ q) i,?_⟩
    intro X i b x j t
    obtain ⟨y,rfl⟩ := mem_range.mp i
    obtain ⟨z,rfl⟩ := mem_range.mp j
    have u := a _ (l y.property)
    have v := a _ (r z.property)
    exact mem_range.mpr ⟨⟨_,e.2 _ y.property ((w.elem.mem u hk).mpr b)
      _ z.property ((w.elem.mem v u).mpr t)⟩,rfl⟩
  intro e
  refine ⟨fun _ i => (image_in w hu r (l i)).mp (e.1 _ (mem_range.mpr ⟨⟨_,i⟩,rfl⟩)),?_⟩
  intro X i b x j t
  exact (image_in w hu l (r j)).mp (e.2 _ (mem_range.mpr ⟨⟨_,i⟩,rfl⟩)
    ((w.elem.mem (a _ (l i)) hk).mp b) _ (mem_range.mpr ⟨⟨_,j⟩,rfl⟩)
    ((w.elem.mem (a _ (r j)) (a _ (l i))).mp t))

theorem covered_part (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (s : Site M κ U P) : q ∈ covered (w.map P) (canonical w U P) ↔
      q ∈ w.map P ∧ q ⊆ imageSupport w.map U := by
  have k := w.elem.maps (w.model.1.rank_mem w.card.2.1.1)
  rw [covered_eq w.model_target (w.forcing.zfc w.gen w.model.2) w.internal (Poveda.old w cnt unb)
    k (w.elem.maps s.levels.member) (s.image_club w) (s.generic w unb) (s.inside w)]
  unfold OrderTest.restricted
  rw [mem_sep,s.union w unb]
  exact and_congr_right (fun _ => ⟨fun h _ => h _,fun h _ i => h i⟩)

abbrev over (_w : Founded M κ g) (U Γ : Z) := conditions (extension M g) U Γ
abbrev rel (w : Founded M κ g) (U Γ : Z) := endSteps (rankIn M κ) (over w U Γ)

theorem over_base (b : Basis M U Γ) : Base (extension M g) (over w U Γ) (rel w U Γ) := by
  have s := w.forcing.ground w.gen
  exact step_base (w.forcing.zf w.gen) (s (w.model.1.rank_mem w.card.2.1.1))
    (conditions_mem (w.forcing.zf w.gen) (s b.levels.member) (s (countable_parts b.count).1))

theorem step (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (b : Basis M U Γ) (i : p ∈ over w U Γ) (j : q ∈ over w U Γ) :
    relates (rel w U Γ) p q ↔
      relates (relation w (conditions M U Γ)) (imageSupport w.map p) (imageSupport w.map q) := by
  have h {p} (l : p ∈ over w U Γ) := (sample_iff w cnt unb b (parts l).1).mp l
  rw [end_step,end_step,and_iff_right i,and_iff_right j,and_iff_right (h i),and_iff_right (h j)]
  exact end_map w b.levels.member (w.model.1.rank_mem w.card.2.1.1) (Blend.inside j) (Blend.inside i)

end
end UniversalDet.Foundations.SeedOrder
