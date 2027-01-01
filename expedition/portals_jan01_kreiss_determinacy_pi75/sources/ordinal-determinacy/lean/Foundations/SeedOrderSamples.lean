import Foundations.SeedOrderCount

/-! The same closure rules define the larger forcing in the
tower extension. On pointwise images these are precisely the rules
from the image structure. -/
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

def Stable (U Γ p : Z) := (∅ : Z) ∈ p ∧ Tower.Closes Γ U p

theorem condition_iff : p ∈ conditions M U Γ ↔ p ∈ CountableIn M U ∧ Stable U Γ p :=
  ⟨parts,fun ⟨i,l,t⟩ => mem_sep.mpr ⟨mem_sep.mpr ⟨i,t⟩,l⟩⟩

variable (w : Founded M κ g)

theorem empty_map : w.map ∅ = ∅ := by
  rw [← show natZ 0 = ∅ by simp [natZ]]
  exact w.image.nat 0

theorem stable_iff (b : Basis M U Γ) (s : p ⊆ U) :
    Stable U Γ p ↔ Stable (w.map U) (w.map Γ) (imageSupport w.map p) := by
  have h := b.levels.member
  have u := countable_parts b.count
  have e : ∅ ∈ p ↔ (∅ : Z) ∈ imageSupport w.map p := by
    have t := image_in w h s b.levels.empty
    rw [empty_map w] at t
    exact t.symm
  apply and_congr e
  have l : w.map Γ = imageSupport w.map Γ := countable_image w.model.1 w.image b.count
  rw [l]
  constructor
  · intro c f hf x hx y hy z _ a
    obtain ⟨g,rfl⟩ := mem_range.mp hf
    obtain ⟨i,rfl⟩ := mem_range.mp hx
    obtain ⟨j,rfl⟩ := mem_range.mp hy
    obtain ⟨_,q,t,v⟩ := recover_value w (u.2 g.property) h (s i.property) (s j.property) a
    exact mem_range.mpr ⟨⟨_,c _ g.property _ i.property _ j.property _ q t⟩,v⟩
  intro c f hf x hx y hy z hz t
  have a := link_map w (u.2 hf) h (s hx) (s hy) t
  have i := (w.elem.mem (w.model.1.trans _ h hz) h).mp hz
  exact (image_in w h s hz).mp (c _ (mem_range.mpr ⟨⟨_,hf⟩,rfl⟩)
    _ (mem_range.mpr ⟨⟨_,hx⟩,rfl⟩) _ (mem_range.mpr ⟨⟨_,hy⟩,rfl⟩) _ i a)

theorem map_iff (b : Basis M U Γ) (i : q ∈ CountableIn w.target (w.map U)) :
    q ∈ w.map (conditions M U Γ) ↔ Stable (w.map U) (w.map Γ) q := by
  have m := w.model.1
  have u := b.levels.member
  have s := countable_in m u
  let P := conditions M U Γ
  have c : Expressible (fun _ (r : Fin 5 → Z) =>
      ∀ x ∈ r 0, x ∈ r 1 ↔ r 2 ∈ x ∧ Tower.Closes (r 3) (r 4) x) := by
    apply Expressible.boundedAll
    apply Expressible.iff (by firstOrder)
    apply Expressible.conj (by firstOrder)
    unfold Tower.Closes
    apply Expressible.boundedAll
    apply Tower.closed_code
  have a : InModel M ![CountableIn M U,P,∅,Γ,U] := by
    intro j; fin_cases j; exact s; exact b.club.member; exact m.empty
    exact (countable_parts b.count).1; exact u
  have t : ∀ x ∈ w.map (CountableIn M U), x ∈ w.map P ↔
      w.map ∅ ∈ x ∧ Tower.Closes (w.map Γ) (w.map U) x :=
    (c.transfer w.elem m.trans w.trans _ a).mp
      (fun _ h => condition_iff.trans (and_iff_right h))
  rw [space_map w u,empty_map w] at t
  exact t _ i

theorem count_eq (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (u : U ∈ M) : CountableIn (extension M g) (w.map U) = CountableIn w.target (w.map U) :=
  same_countable w.model_target.1 w.internal (Poveda.old w cnt unb) (w.elem.maps u)

theorem sample_iff (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (b : Basis M U Γ) (i : p ∈ CountableIn (extension M g) U) :
    p ∈ conditions (extension M g) U Γ ↔ imageSupport w.map p ∈ w.map (conditions M U Γ) := by
  have h := b.levels.member
  have t := direct_count w h i
  rw [count_eq w cnt unb h] at t
  rw [condition_iff,and_iff_right i,map_iff w b t,stable_iff w b (countable_parts i).2]

theorem pre_sample (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (b : Basis M U Γ) (q' : q ∈ w.map (conditions M U Γ)) (s : q ⊆ imageSupport w.map U) :
    ∃ p ∈ conditions (extension M g) U Γ, imageSupport w.map p = q := by
  have h := b.levels.member
  have c := (Persist.club_image w.model.1 w.image w.model_target.1 h b.club).domain q'
  change q ∈ CountableIn w.target (w.map U) at c
  rw [← count_eq w cnt unb h] at c
  obtain ⟨_,i,rfl⟩ := pre_count w h c s
  exact ⟨_,(sample_iff w cnt unb b i).mpr q',rfl⟩

end
end UniversalDet.Foundations.SeedOrder
