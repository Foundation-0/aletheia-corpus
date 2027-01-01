import Foundations.BlendBasic

/-! Conditions closed under the chosen operations and two ways
of extending their domains by a two-input hull. -/
namespace UniversalDet.Foundations.Blend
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

def conditions (M U Γ : Z) := (Tower.joint M U Γ).sep fun X => (∅ : Z) ∈ X

structure Basis (M U Γ : Z) : Prop where
  model : ModelsZFC M
  levels : Levels M U
  count : Γ ∈ CountableIn M (ops M U)
  algebra : Algebra U Γ
  initial : Initial U Γ

theorem parts (h : X ∈ conditions M U Γ) :
    X ∈ CountableIn M U ∧ (∅ : Z) ∈ X ∧ Tower.Closes Γ U X := by
  obtain ⟨k,y⟩ := mem_sep.mp h
  exact ⟨(mem_sep.mp k).1,y,(mem_sep.mp k).2⟩

theorem inside (h : X ∈ conditions M U Γ) : X ⊆ U := (countable_parts (parts h).1).2

namespace Basis
variable (ρ : Basis M U Γ)
include ρ

theorem club : ClosedUnbounded M U (conditions M U Γ) := by
  have m := ρ.model
  have hu := ρ.levels.member
  have j := joint_club m hu ρ.count
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) => v (some 0) ∈ v none) := by firstOrder
  refine ⟨e.sep m.1 j.member (fun _ => ∅) (fun _ => m.1.empty),fun _ k => (parts k).1,?_,?_⟩
  · intro X h
    obtain ⟨Y,k,i⟩ := j.cofinal _ (adjoin_countable m.1 hu h ρ.levels.empty)
    exact ⟨_,mem_sep.mpr ⟨k,i (mem_insert _ _)⟩,fun _ l => i (mem_insert_iff.mpr (.inr l))⟩
  intro f hf k inc
  exact mem_sep.mpr ⟨j.closed f hf (fun i => (mem_sep.mp (k i)).1) inc,
    chain_iff.mpr ⟨0,(parts (k 0)).2.1⟩⟩

theorem basic (h : X ∈ conditions M U Γ) : Basic U X ∧ Packs Γ X :=
  ρ.initial _ (inside h) (parts h).2.1 (parts h).2.2

theorem site (s : rankIn M κ ⊆ U) : Site M κ U (conditions M U Γ) :=
  ⟨ρ.levels,s,ρ.club,fun _ h => (ρ.basic h).1⟩

theorem add (x : X ∈ conditions M U Γ) (y : Y ∈ CountableIn M U)
    (n : Y.Nonempty) (p : Packs Γ Y) :
    mix U Γ X Y ∈ conditions M U Γ ∧ X ⊆ mix U Γ X Y ∧ Y ⊆ mix U Γ X Y := by
  have h := (parts x).2.1
  have s := inside x
  have t := (countable_parts y).2
  have k := ρ.algebra.contains s t ⟨_,h⟩ n
  exact ⟨mem_sep.mpr ⟨mem_sep.mpr ⟨mix_count ρ.model ρ.levels.member ρ.count (parts x).1 y,
    ρ.algebra.closes s t (ρ.basic x).2 p⟩,k.1 h⟩,k⟩

theorem join (x : X ∈ conditions M U Γ) (y : Y ∈ conditions M U Γ) :
    mix U Γ X Y ∈ conditions M U Γ ∧ X ⊆ mix U Γ X Y ∧ Y ⊆ mix U Γ X Y :=
  ρ.add x (parts y).1 ⟨_,(parts y).2.1⟩ (ρ.basic y).2

end Basis
end
end UniversalDet.Foundations.Blend
