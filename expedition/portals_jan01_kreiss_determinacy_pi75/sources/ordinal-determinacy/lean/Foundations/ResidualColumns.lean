import Foundations.ResidualLookup

/-! Reflect collapse columns and compatible refinements into a
countable sample of the collapse extension. -/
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

theorem marked_club (d : Ground M κ) (v : ModelsZFC V) (i : M ⊆ V)
    (hu : U ∈ V) (s : ideals M κ ⊆ U) :
    HoldsClub V U (fun a => ∀ x ∈ a, x ∈ levy κ → marked M κ x ∈ a) := by
  let T : Rule3 (Fin 4) := fun _ r x _ z => x ∈ r 0 → z ∈ r 1 ∧
    ∀ p ∈ r 2, p ∈ z ↔ pair x p ∈ r 3
  have c : Described3 T := by intro β r x y z; unfold T; firstOrder
  have h : InModel V ![levy κ,ideals M κ,nodes M κ,Double.table M κ] := by
    intro j; fin_cases j
    exact i d.collapse.order.conditions
    exact i (ideals_mem d)
    exact i d.nodes_mem
    exact i d.table_mem
  have l := answer_club v hu c h (by
    intro x hx _ _
    by_cases a : x ∈ levy κ
    · have b := marked_ideal d a
      exact ⟨_,s b,fun _ => ⟨b,fun _ p => mem_sep.trans (and_iff_right p)⟩⟩
    exact ⟨_,hx,fun j => (a j).elim⟩)
  apply l.mono
  intro a _ w x j r
  obtain ⟨Y,y,u⟩ := w _ j _ j
  obtain ⟨z,o⟩ := u r
  have e : Y = marked M κ x := by
    ext p
    exact ⟨fun b => let k := (ideal.mp z).2.1 _ b; mem_sep.mpr ⟨k,(o _ k).mp b⟩,
      fun b => (o _ (mem_sep.mp b).1).mpr (mem_sep.mp b).2⟩
  exact e ▸ y

theorem refines_club (d : Ground M κ) (h : LevyGeneric M κ H) (ht : t ∈ Double.quotient M κ H)
    (hu : U ∈ extension M H) (s : rankIn M κ ⊆ U) :
    HoldsClub (extension M H) U (fun a => ∀ x ∈ a, x ∈ H → RefinesAt M κ (a ∩ rankIn M κ) t x) := by
  let T : Rule3 (Fin 5) := fun _ r x _ z =>
    x ∈ r 0 → z ∈ r 1 ∧ relates (r 2) z (r 3) ∧ pair x z ∈ r 4
  have c : Described3 T := by intro β r x y z; unfold T relates; firstOrder
  have v := d.collapse.zfc h d.model.2
  have i := d.collapse.ground h
  have k := small d.model.1 d.card
  have y : InModel (extension M H) ![H,rankIn M κ,steps M κ,t,Double.table M κ] := by
    intro j; fin_cases j
    exact d.collapse.generic_mem h
    exact i d.cap
    exact i d.steps_mem
    exact i (d.base.point (quotient_sub ht))
    exact i d.table_mem
  have l := answer_club v hu c y (by
    intro x hx _ _
    by_cases a : x ∈ H
    · obtain ⟨_,b,r,o⟩ := (mem_sep.mp ht).2 _ a
      exact ⟨_,s (k b),fun _ => ⟨k b,r,o⟩⟩
    exact ⟨_,hx,fun j => (a j).elim⟩)
  apply l.mono
  intro a _ w x j r
  obtain ⟨_,b,u⟩ := w _ j _ j
  obtain ⟨z,o⟩ := u r
  exact ⟨_,mem_inter.mpr ⟨b,z⟩,o⟩

theorem beta_column (d : Ground M κ) (l : β < κ) (b : Ordinal.omega0 < β)
    (lim : IsSuccLimit β) (hx : x ∈ levy β) : x ∈ rankIn M β :=
  rankIn_iff.mpr ⟨d.collapse.point (levy_mono l.le hx),condition_rank lim b hx⟩

end
end UniversalDet.Foundations.Residual
