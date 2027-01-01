import Foundations.PartialsProper

/-! The full collapse generic determines the partial generic
filter over the tower extension, by exact initial segments. -/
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

theorem at_level (w : Founded M κ g) (h : LevyGeneric M κ H)
    (t : LevyGeneric M α G) (l : α < κ) (s : G ⊆ H) : G = H ∩ levy α :=
  maximal w.model.1 (Preserve.low (small_levy w.model.1 w.card l)) t
    ((band_split l.le).first w.model.1 (levy_in w.model.1 w.card.2.1.1) h)
    (fun _ k => mem_inter.mpr ⟨s k,t.cond _ k⟩)

theorem part_in (w : Founded M κ g) (h : LevyGeneric M κ H)
    (a : G ∈ body M κ g) (s : G ⊆ H) : G ∈ extension M H := by
  obtain ⟨_,α,l,t⟩ := inside.mp a
  have b := levy_order w.model.1 w.card.2.1.1
  rw [at_level w h t l s]
  exact (b.zf h).intersection (b.generic_mem h)
    (b.ground h (Preserve.low (small_levy w.model.1 w.card l)))

theorem comparable (w : Founded M κ g) (h : LevyGeneric M κ H)
    (a : A ∈ body M κ g) (b : B ∈ body M κ g)
    (s : A ⊆ H) (t : B ⊆ H) : A ⊆ B ∨ B ⊆ A := by
  obtain ⟨_,α,l,u⟩ := inside.mp a
  obtain ⟨_,β,r,v⟩ := inside.mp b
  rw [at_level w h u l s,at_level w h v r t]
  exact (le_total α β).imp
    (fun j _ x => mem_inter.mpr ⟨(mem_inter.mp x).1,levy_mono j (mem_inter.mp x).2⟩)
    (fun j _ x => mem_inter.mpr ⟨(mem_inter.mp x).1,levy_mono j (mem_inter.mp x).2⟩)

theorem recover (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (f : RevGen (extension M g) (body M κ g) F) :
    F = (body M κ g).sep fun G => G ⊆ ⋃₀ F := by
  have b := base w
  ext G
  constructor
  · exact fun l => mem_sep.mpr ⟨f.cond _ l,fun _ z => mem_sUnion.mpr ⟨_,l,z⟩⟩
  intro y
  obtain ⟨a,s⟩ := mem_sep.mp y
  have c : Expressible (fun _ (u : Option (Fin 1) → Z) =>
    ∀ z ∈ u (some 0), z ∈ u none) := by firstOrder
  have d := c.sep b.model b.order.conditions (fun _ => G) (fun _ => b.point a)
  obtain ⟨J,hJ,h⟩ := revMeet b.model b.order.conditions f d sep_subset (by
    intro K k
    have z := f.cond _ k
    rcases comparable w (full w cnt f) a z s (fun _ x => mem_sUnion.mpr ⟨_,k,x⟩) with t|t
    · exact ⟨_,mem_sep.mpr ⟨z,t⟩,fun _ j => j⟩
    exact ⟨_,mem_sep.mpr ⟨a,fun _ j => j⟩,t⟩)
  exact up f hJ a (mem_sep.mp h).2

theorem both (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (f : RevGen (extension M g) (body M κ g) F)
    (v : ModelsZF V) (i : extension M g ⊆ V) (h : ⋃₀ F ∈ V) :
    extension (extension M g) F ⊆ V := by
  apply extension_inside v i
  have c : Expressible (fun _ (u : Option (Fin 1) → Z) =>
    ∀ z ∈ u none, z ∈ u (some 0)) := by firstOrder
  exact Eq.mpr (congrArg (fun x => x ∈ V) (recover w cnt f))
    (c.sep v (i (base w).order.conditions) (fun _ => ⋃₀ F) (fun _ => h))

end
end UniversalDet.Foundations.Partials
