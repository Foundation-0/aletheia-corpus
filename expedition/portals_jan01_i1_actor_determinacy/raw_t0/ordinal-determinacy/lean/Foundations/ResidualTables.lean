import Foundations.ResidualColumns

/-! Countable samples containing names for their quotient dense sets,
the lifted requests, and the witnesses for any positive answers. -/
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

theorem names_club (d : Ground M κ) (h : LevyGeneric M κ H)
    (hu : U ∈ extension M H) (s : tables M κ ⊆ U) :
    HoldsClub (extension M H) U (fun a => ∀ D ∈ a, D ∈ residualOpens M κ H →
      ∃ T ∈ a, T ∈ tables M κ ∧ Names (nodes M κ) T H D) := by
  let L : Rule3 (Fin 4) := fun _ r x _ z =>
    x ∈ r 0 → z ∈ r 1 ∧ Names (r 2) z (r 3) x
  have c : Described3 L := by intro β r x y z; unfold L Names; firstOrder
  have v := d.collapse.zfc h d.model.2
  have i := d.collapse.ground h
  have b := d.residual_base h
  have y : InModel (extension M H) ![residualOpens M κ H,tables M κ,nodes M κ,H] := by
    intro j; fin_cases j
    exact openSets_in v.1 b.order.conditions b.order.order
    exact i (tables_mem d)
    exact i d.nodes_mem
    exact d.collapse.generic_mem h
  have l := answer_club v hu c y (by
    intro x hx _ _
    by_cases a : x ∈ residualOpens M κ H
    · obtain ⟨_,j,r⟩ := named d h a
      exact ⟨_,s j,fun _ => ⟨j,r⟩⟩
    exact ⟨_,hx,fun j => (a j).elim⟩)
  apply l.mono
  intro a _ w x j r
  obtain ⟨_,b,u⟩ := w _ j _ j
  exact ⟨_,b,u r⟩

def Decoded (P R Q T U r : Z) :=
  Double.Answer P R Q T U r ∨ ¬ ∃ z ∈ P, Double.Answer P R Q T U z ∧ relates R z r

theorem decoded_iff (i : r ∈ nodes M κ) :
    r ∈ Double.lift M κ T ↔ Decoded (nodes M κ) (steps M κ) (levy κ) (Double.table M κ) T r := by
  unfold Double.lift answers Decoded
  rw [mem_sep,and_iff_right i,mem_sep,and_iff_right i]
  simp only [mem_sep,and_assoc]

theorem lifts_club (d : Ground M κ) (v : ModelsZFC V) (i : M ⊆ V)
    (hu : U ∈ V) (s : ideals M κ ⊆ U) :
    HoldsClub V U (fun a => ∀ T ∈ a, T ∈ tables M κ → Double.lift M κ T ∈ a) := by
  let L : Rule3 (Fin 6) := fun _ r x _ z => x ∈ r 0 → z ∈ r 1 ∧
    ∀ p ∈ r 2, p ∈ z ↔ Decoded (r 2) (r 3) (r 4) (r 5) x p
  have c : Described3 L := by intro β r x y z; unfold L Decoded Double.Answer relates; firstOrder
  have h : InModel V ![tables M κ,ideals M κ,nodes M κ,steps M κ,levy κ,Double.table M κ] := by
    intro j; fin_cases j
    exact i (tables_mem d)
    exact i (ideals_mem d)
    exact i d.nodes_mem
    exact i d.steps_mem
    exact i d.collapse.order.conditions
    exact i d.table_mem
  have l := answer_club v hu c h (by
    intro x hx _ _
    by_cases a : x ∈ tables M κ
    · have b := request_ideal (d.lift_open (mem_inter.mp a).2)
      exact ⟨_,s b,fun _ => ⟨b,fun _ p => decoded_iff p⟩⟩
    exact ⟨_,hx,fun j => (a j).elim⟩)
  apply l.mono
  intro a _ w x j r
  obtain ⟨Y,y,u⟩ := w _ j _ j
  obtain ⟨z,o⟩ := u r
  have e : Y = Double.lift M κ x := by
    ext p
    constructor
    · intro b
      have k := (ideal.mp z).2.1 _ b
      exact (decoded_iff k).mpr ((o _ k).mp b)
    intro b
    have k := (mem_sep.mp b).1
    exact (o _ k).mpr ((decoded_iff k).mp b)
  exact e ▸ y

theorem witness_club (d : Ground M κ) (v : ModelsZFC V) (i : M ⊆ V)
    (hu : U ∈ V) (s : rankIn M κ ⊆ U) :
    HoldsClub V U (fun a => ∀ T ∈ a, ∀ r ∈ answers M κ T, r ∈ a →
      ∃ t ∈ a ∩ rankIn M κ, Witness M κ T r t) := by
  let L : Rule3 (Fin 4) := fun _ r x y z =>
    Double.Answer (r 0) (r 1) (r 2) (r 3) x y → z ∈ r 0 ∧
      ∃ p ∈ r 2, pair z p ∈ x ∧ relates (r 1) y z ∧ pair p y ∈ r 3
  have c : Described3 L := by intro β r x y z; unfold L Double.Answer relates; firstOrder
  have h : InModel V ![nodes M κ,steps M κ,levy κ,Double.table M κ] := by
    intro j; fin_cases j
    exact i d.nodes_mem
    exact i d.steps_mem
    exact i d.collapse.order.conditions
    exact i d.table_mem
  have k := Double.small d.model.1 d.card
  have l := answer_club v hu c h (by
    intro x hx y _
    by_cases p : Double.Answer (nodes M κ) (steps M κ) (levy κ) (Double.table M κ) x y
    · obtain ⟨_,b,u⟩ := p
      exact ⟨_,s (k b),fun _ => ⟨b,u⟩⟩
    exact ⟨_,hx,fun j => (p j).elim⟩)
  apply l.mono
  intro a _ w x j r o b
  obtain ⟨_,y,u⟩ := w _ j _ b
  have z := u (mem_sep.mp o).2
  exact ⟨_,mem_inter.mpr ⟨y,k z.1⟩,z⟩

end
end UniversalDet.Foundations.Residual
